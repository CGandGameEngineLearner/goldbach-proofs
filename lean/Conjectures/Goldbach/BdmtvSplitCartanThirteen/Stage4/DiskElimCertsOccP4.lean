import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertOccLift

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied Residue Disk `P4`
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ## Occupied Disk `P4` (`H₁` and `H₂` mod `49`, `g = 3 * H₁`, `g₁ = 1 mod 7`) -/
private def t2P4_invD5 : ModSer5 := ⟨2948, 9743, 13625, 5420, 7168⟩
private def t2P4_pw5 : Fin 3 → ModSer5 := ![⟨5964, 9881, 7190, 13646, 15083⟩, ⟨9216, 1767, 5627, 7398, 4389⟩, ⟨3253, 8693, 8231, 2966, 14597⟩]
private def t2P4_qv5 : Fin 3 → ModSer5 := ![⟨3253, 6523, 9651, 14586, 12228⟩, ⟨12469, 11544, 10970, 14943, 3307⟩, ⟨11929, 6209, 14396, 15776, 11036⟩]
private def t2P4_invDisc5 : ModSer5 := ⟨418, 2816, 8000, 14496, 11331⟩
private def t2P4_va5 : Fin 3 → ModSer5 := ![⟨15571, 13575, 15552, 451, 16678⟩, ⟨8898, 2434, 4147, 2331, 16460⟩, ⟨10135, 5666, 8336, 7841, 12059⟩]
private def t2P4_FPw5 : Stage2.V 3 ModSer5 := mkV3 ⟨5964, 9881, 7190, 13646, 15083⟩ ⟨10301, 14603, 10390, 14722, 16024⟩ ⟨1085, 12836, 4763, 7324, 11635⟩ ⟨5963, 8256, 7441, 8279, 1396⟩ ⟨3795, 12399, 3973, 12637, 15241⟩ ⟨1085, 12836, 4763, 7324, 11635⟩ ⟨1627, 3534, 4241, 7203, 455⟩ ⟨5963, 8256, 7441, 8279, 1396⟩ ⟨10301, 14603, 10390, 14722, 16024⟩ ⟨5964, 9881, 7190, 13646, 15083⟩
private def t2P4_B3 : Fin 3 → Disk11 := ![.V0, .V2, .P5]
private def t2P4_m4 : Fin 3 → ℕ := ![1958, 444, 0]
private def t2P4_s5 : Fin 3 → ModSer5 := ![⟨0, 9769, 9565, 4760, 1552⟩, ⟨0, 6928, 8370, 1346, 4420⟩, ⟨0, 0, 16798, 9, 8317⟩]

private lemma toModSer5_fPw_P4 : ∀ e, toModSer5 (fPwCubicPS .P4 0 e) = t2P4_FPw5 e := by
  have hPw := (toModSer5_t2PwQv .P4 0 t2P4_invD5 (by decide +kernel)
    t2P4_pw5 t2P4_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)).1
  have hmap : Stage2.mapV 3 toModSer5 (fPwCubicPS .P4 0) = t2P4_FPw5 := by
    unfold fPwCubicPS
    simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_mulV 1 2, Stage2.mapV_mulV 1 1, hPw]
    have hW : Stage2.mapV 1 toModSer5 (Stage2.linFormV1 0 1 (PowerSeries.C ((0 : ℤ) : ℤ_[7]))) =
        Stage2.linFormV1 (0 : ModSer5) 1 (0 : ModSer5) := by
      unfold Stage2.linFormV1
      simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, map_zero, map_one, toModSer5_C_int]; rfl
    have hL : Stage2.mapV 1 toModSer5 (Stage2.linFormV1 (1 : PowerSeries ℤ_[7]) 1 1) =
        Stage2.linFormV1 (1 : ModSer5) 1 1 := by
      unfold Stage2.linFormV1
      simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, map_one]
    rw [hW, hL]; decide +kernel
  exact fun e => congrFun hmap e

private theorem t2P4_direct_cert :
    ∃ (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ i, evalPS (7 * m0 i) (dvd_mul_right 7 (m0 i))
        (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (fPwCubicPS .P4 0)) (t2P4_B3 i)) = 0)
      (h1 : ∀ i, PadicInt.toZMod (PowerSeries.coeff 1
        (shiftPS (m0 i) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (fPwCubicPS .P4 0)) (t2P4_B3 i)))) ≠ 0),
      (∀ i, PadicInt.toZModPow 4 (m0 i) = (t2P4_m4 i : ZMod (7 ^ 4))) ∧
      (∀ i, toModSer5 (henselRootPSFrom 3 (fPwCubicPS .P4 0) (t2P4_B3 i) (m0 i) (h0 i) (h1 i)) = t2P4_s5 i) ∧
      ∀ (m : ℤ_[7]) (T2_div : Stage2.Div ℚ_[7])
        (_hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2)
          (fun a b c => qcT2ChowW a b c (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2)),
        let mR : Fin 3 → ℤ_[7] := fun i => m0 i + m * evalPS (7 * m) (dvd_mul_right 7 m)
          (henselRootPSFromTilde 3 (fPwCubicPS .P4 0) (t2P4_B3 i) (m0 i) (h0 i) (h1 i))
        T2_div = ∑ i : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t2P4_B3 i) (mR i))) 1 ∧
        ∀ i : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mR i)) =
          mod5To4 (henselM5 (t2P4_m4 i) (t2P4_s5 i) (PadicInt.toZModPow 5 m)) :=
  direct_T2_hensel .P4 0 t2P4_invD5 t2P4_pw5 t2P4_qv5 t2P4_invDisc5 t2P4_va5
    (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) t2P4_B3 ![0, 3, 6] (by decide)
    (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (fun i => match i with | 0 => ⟨5, by decide +kernel⟩ | 1 => ⟨1, by decide +kernel⟩ | 2 => ⟨1, by decide +kernel⟩)
    t2P4_FPw5 toModSer5_fPw_P4 t2P4_m4 t2P4_s5 (by decide)
    (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel)

/-! ### Moving Cubic `t3P4` (`T3` on `P4`, `r=0, M=5, lam=0, rlines=[1], fix=[('P2', 1), ('P5', 1)], B3=['V0', 'V1', 'V2']`) -/
private def t3P4_e0 : Stage2.V 3 ℤ := mkV3 1 (-1) (-5) 0 3 6 0 0 0 0
private def t3P4_b : Fin 4 → Stage2.V 3 ℤ := ![
  mkV3 (-31) 25 101 (-48) (-57) 0 54 0 0 0,
  mkV3 1 0 (-3) (-1) 0 0 0 3 0 0,
  mkV3 (-1) 1 3 0 (-5) 0 0 0 6 0,
  mkV3 2 (-2) (-7) 0 6 0 0 0 0 9]
private def t3P4_invD5 : ModSer5 := ⟨10966, 1853, 1588, 12213, 13217⟩
private def t3P4_g5 : Fin 15 → ModSer5 := ![⟨1, 0, 0, 0, 0⟩, ⟨5919, 11030, 14289, 11636, 11013⟩, ⟨316, 6848, 4811, 5532, 13203⟩, ⟨13493, 4791, 1385, 3849, 8197⟩, ⟨12888, 7828, 928, 14064, 5128⟩, ⟨2368, 7569, 7032, 3913, 15167⟩, ⟨5603, 11284, 1462, 6282, 14073⟩, ⟨6865, 7824, 7913, 226, 4031⟩, ⟨1131, 7798, 1916, 4523, 15339⟩, ⟨10258, 445, 15563, 13984, 8536⟩, ⟨15229, 8132, 14130, 3991, 13700⟩, ⟨10100, 4990, 8653, 12792, 15562⟩, ⟨5050, 49, 3371, 12651, 480⟩, ⟨12888, 15140, 10918, 162, 362⟩, ⟨10363, 12196, 6487, 16419, 2836⟩]
private def t3P4_pw5 : Fin 4 → ModSer5 := ![⟨10363, 12196, 6487, 16419, 2836⟩, ⟨11757, 16758, 13436, 4156, 16327⟩, ⟨10258, 445, 15563, 13984, 8536⟩, ⟨14439, 9238, 9775, 12894, 1640⟩]
private def t3P4_qv5 : Fin 4 → ModSer5 := ![⟨3919, 1667, 5889, 16645, 16445⟩, ⟨15229, 8132, 14130, 3991, 13700⟩, ⟨11204, 5523, 15345, 10525, 2734⟩, ⟨5919, 11030, 14289, 11636, 11013⟩]
private def t3P4_invDisc5 : ModSer5 := ⟨1654, 1419, 1794, 6195, 3419⟩
private def t3P4_va5 : Fin 4 → ModSer5 := ![⟨1969, 672, 4560, 4663, 5115⟩, ⟨14539, 11665, 3427, 15963, 11331⟩, ⟨14962, 5957, 15514, 10596, 10047⟩, ⟨3680, 9214, 16584, 7443, 2205⟩]
private def t3P4_M5 : Matrix (Fin 4) (Fin 4) ModSer5 := ![![⟨12674, 14030, 7927, 11125, 6177⟩, ⟨11255, 16378, 15802, 14784, 8364⟩, ⟨12164, 11343, 3805, 6711, 15716⟩, ⟨16606, 10985, 10936, 12455, 197⟩], ![⟨9103, 2421, 3079, 6029, 4602⟩, ⟨1665, 790, 5256, 5151, 1180⟩, ⟨3637, 8651, 3841, 8867, 4589⟩, ⟨4553, 9614, 1760, 7698, 8616⟩], ![⟨12618, 6585, 1738, 11997, 2998⟩, ⟨10303, 11213, 6731, 12494, 10749⟩, ⟨10724, 74, 10484, 7427, 11365⟩, ⟨9156, 13964, 12857, 4822, 6859⟩], ![⟨2726, 13707, 11894, 2347, 8237⟩, ⟨1805, 14324, 16438, 863, 13786⟩, ⟨953, 5086, 13557, 9230, 6325⟩, ⟨9672, 7902, 13493, 6750, 16696⟩]]
private def t3P4_invM7 : Matrix (Fin 4) (Fin 4) (ZMod 7) := ![![5, 6, 3, 0], ![6, 3, 4, 0], ![1, 1, 6, 6], ![5, 1, 2, 6]]
private def t3P4_rhs5 : Fin 4 → ModSer5 := ![⟨12668, 15144, 10019, 3148, 7192⟩, ⟨9081, 5321, 9232, 1259, 4752⟩, ⟨12900, 15264, 124, 1870, 6816⟩, ⟨2222, 2402, 7016, 11575, 8822⟩]
private def t3P4_beta5 : Fin 4 → ModSer5 := ![⟨14356, 3113, 11241, 5785, 14349⟩, ⟨8404, 4331, 11325, 1860, 9469⟩, ⟨13130, 13991, 625, 14192, 4092⟩, ⟨2976, 7006, 6314, 3935, 7322⟩]
private def t3P4_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨9980, 8691, 10997, 1080, 12184⟩ ⟨13130, 10576, 110, 16491, 12033⟩ ⟨14702, 8632, 202, 5491, 3690⟩ ⟨8402, 14315, 3738, 6179, 7673⟩ ⟨7881, 13131, 15881, 9466, 12315⟩ ⟨6, 0, 0, 0, 0⟩ ⟨2102, 32, 1962, 9864, 1724⟩ ⟨8405, 12993, 361, 5580, 11600⟩ ⟨11552, 16718, 3750, 1117, 7745⟩ ⟨9977, 12633, 6405, 1801, 15477⟩
private def t3P4_B3 : Fin 3 → Disk11 := ![.V0, .V1, .V2]
private def t3P4_m4 : Fin 3 → ℕ := ![1747, 2360, 1135]
private def t3P4_s5 : Fin 3 → ModSer5 := ![⟨0, 15303, 16571, 1983, 16582⟩, ⟨0, 8500, 15966, 3837, 7584⟩, ⟨0, 15456, 12319, 7305, 15082⟩]
private def t3P4_mon (m : Stage2.ReducedMon 3) : Fin 4 → ModSer5 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨10902, 742, 1876, 13824, 5298⟩, ⟨1208, 84, 2255, 20, 784⟩, ⟨5470, 12498, 15415, 12602, 12198⟩, ⟨5875, 16026, 13561, 9104, 15⟩]
  | 2, 1, 0 => ![⟨10498, 9290, 15169, 15909, 9724⟩, ⟨10296, 1934, 13725, 10124, 5853⟩, ⟨7121, 8145, 15762, 1095, 15562⟩, ⟨8168, 1542, 7252, 15108, 4268⟩]
  | 2, 0, 1 => ![⟨9943, 14449, 512, 12830, 3194⟩, ⟨3179, 15134, 9244, 15005, 685⟩, ⟨11510, 2075, 6642, 12698, 10785⟩, ⟨4993, 16599, 8092, 393, 15513⟩]
  | 1, 2, 0 => ![⟨858, 6263, 4538, 15348, 13645⟩, ⟨5905, 5280, 4922, 12674, 3589⟩, ⟨6967, 15572, 5593, 15714, 677⟩, ⟨14079, 8985, 5817, 10169, 10133⟩]
  | 1, 1, 1 => ![⟨6208, 11959, 14079, 16150, 6354⟩, ⟨3180, 4554, 11077, 9034, 15879⟩, ⟨5904, 197, 16763, 13593, 1872⟩, ⟨4998, 9143, 8575, 12343, 2098⟩]
  | 1, 0, 2 => ![⟨202, 4962, 13541, 10843, 4626⟩, ⟨12265, 6955, 5339, 3859, 6690⟩, ⟨7566, 12367, 2793, 7158, 4675⟩, ⟨7276, 12049, 235, 1631, 11117⟩]
  | 0, 3, 0 => ![⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩]
  | 0, 2, 1 => ![⟨15949, 10544, 12269, 1459, 3162⟩, ⟨10902, 11527, 11885, 4133, 13218⟩, ⟨9841, 1235, 11214, 1093, 16130⟩, ⟨2727, 7822, 10990, 6638, 6674⟩]
  | 0, 1, 2 => ![⟨10700, 406, 7094, 2212, 11182⟩, ⟨152, 5765, 14542, 5422, 12810⟩, ⟨14683, 8268, 1133, 5333, 14308⟩, ⟨15451, 13786, 9212, 10627, 8343⟩]
  | 0, 0, 3 => ![⟨9085, 8253, 6386, 15999, 4856⟩, ⟨2878, 877, 4417, 10616, 10705⟩, ⟨4533, 11404, 6701, 11865, 8650⟩, ⟨7738, 15679, 11879, 1631, 4130⟩]
  | _, _, _ => 0
private lemma t3P4_hmon_0 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P4_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P4_va5
    quotMul t3P4_pw5 (quotMul t3P4_pw5 (quotPow t3P4_pw5 xQ m.1.1) (quotPow t3P4_pw5 yQ m.1.2.1))
      (quotPow t3P4_pw5 t3P4_va5 m.1.2.2) 0 = t3P4_mon m 0 := by
  dsimp only; revert m; decide +kernel
private lemma t3P4_hmon_1 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P4_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P4_va5
    quotMul t3P4_pw5 (quotMul t3P4_pw5 (quotPow t3P4_pw5 xQ m.1.1) (quotPow t3P4_pw5 yQ m.1.2.1))
      (quotPow t3P4_pw5 t3P4_va5 m.1.2.2) 1 = t3P4_mon m 1 := by
  dsimp only; revert m; decide +kernel
private lemma t3P4_hmon_2 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P4_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P4_va5
    quotMul t3P4_pw5 (quotMul t3P4_pw5 (quotPow t3P4_pw5 xQ m.1.1) (quotPow t3P4_pw5 yQ m.1.2.1))
      (quotPow t3P4_pw5 t3P4_va5 m.1.2.2) 2 = t3P4_mon m 2 := by
  dsimp only; revert m; decide +kernel
private lemma t3P4_hmon_3 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P4_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P4_va5
    quotMul t3P4_pw5 (quotMul t3P4_pw5 (quotPow t3P4_pw5 xQ m.1.1) (quotPow t3P4_pw5 yQ m.1.2.1))
      (quotPow t3P4_pw5 t3P4_va5 m.1.2.2) 3 = t3P4_mon m 3 := by
  dsimp only; revert m; decide +kernel
private lemma t3P4_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P4_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P4_va5
    quotMul t3P4_pw5 (quotMul t3P4_pw5 (quotPow t3P4_pw5 xQ m.1.1) (quotPow t3P4_pw5 yQ m.1.2.1))
      (quotPow t3P4_pw5 t3P4_va5 m.1.2.2) i = t3P4_mon m i := by
  fin_cases i
  · exact t3P4_hmon_0 m
  · exact t3P4_hmon_1 m
  · exact t3P4_hmon_2 m
  · exact t3P4_hmon_3 m
private lemma t3P4_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P4_e0) ∈
    Stage2.homSpace 3 (([1].map (RLineF ℚ_[7])).sum + ([(.P2, 1), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [1] (by decide) [(.P2, 1), (.P5, 1)] (by decide) t3P4_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 t3P4_e0 1 (by decide) (mkV3 0 0 1 0 (-1) (-2) 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) t3P4_e0 hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) t3P4_e0 hfQ (by decide))
private lemma t3P4_hb_R (s : Fin 4) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P4_b s)) ∈
    Stage2.homSpace 3 (([1].map (RLineF ℚ_[7])).sum + ([(.P2, 1), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [1] (by decide) [(.P2, 1), (.P5, 1)] (by decide) (t3P4_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t3P4_b 0) 1 (by decide) (mkV3 0 0 (-49) 18 25 8 (-18) 6 (-18) 6) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) (t3P4_b 0) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t3P4_b 0) hfQ (by decide))
  · exact mem_homSpace_occ [1] (by decide) [(.P2, 1), (.P5, 1)] (by decide) (t3P4_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t3P4_b 1) 1 (by decide) (mkV3 0 0 1 0 0 0 0 (-1) 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) (t3P4_b 1) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t3P4_b 1) hfQ (by decide))
  · exact mem_homSpace_occ [1] (by decide) [(.P2, 1), (.P5, 1)] (by decide) (t3P4_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t3P4_b 2) 1 (by decide) (mkV3 0 0 (-1) 0 1 0 0 0 (-2) 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) (t3P4_b 2) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t3P4_b 2) hfQ (by decide))
  · exact mem_homSpace_occ [1] (by decide) [(.P2, 1), (.P5, 1)] (by decide) (t3P4_b 3) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 (t3P4_b 3) 1 (by decide) (mkV3 0 0 2 0 (-2) (-1) 0 0 0 (-3)) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) (t3P4_b 3) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t3P4_b 3) hfQ (by decide))
private lemma t3P4_disj (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2)) :
    Disjoint (([1].map (RLineF ℚ_[7])).sum + (([(.P2, 1), (.P5, 1)] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t3P4_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t3_chow_poly_spec .P4 0 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E ([1] : List (Fin 4)) ([(.P2, 1), (.P5, 1)] : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 1 1 4 (-1) (by norm_num) goldLine_Q7_eq_smul_1 (by simpa using t3ChowW_ne_zero_of_mod7 .P4 m (-1) 1 4 (by decide +kernel))).symm
    · intro bk hbk; rcases List.mem_cons.mp hbk with rfl | hbk
      · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P4 .P2 m 0 0 (by decide +kernel))
      · rcases List.mem_singleton.mp hbk with rfl
        exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P4 .P5 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V0 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P4 .V0 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V1 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P4 .V1 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V2 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P4 .V2 m m' 0 (by decide +kernel))
private theorem t3P4_cert :
    ∃ (vA : Fin 4 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 0 (t3PwPS .P4 0) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P4_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P4 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P4_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P4_b s)) hM_det)) (t3P4_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P4 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P4_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P4_b s)) hM_det)) (t3P4_B3 j)))) ≠ 0),
      let fA := chowMovingF 0 (t3PwPS .P4 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P4_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P4_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t3P4_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t3P4_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t3P4_B3 j) (m0 j) (h0 j) (h1 j)) = t3P4_s5 j) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2) (fun a b c => qcT3ChowW a b c (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t3P4_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3P4_m4 j) (t3P4_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P4 m).1.support (subD0Q7 4 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P4 m) (subD0Q7 4 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) : ℚ_[7]) / (((diskParam .P4 m).1 : ℚ_[7]) + (diskParam .P4 m).2.1 + (diskParam .P4 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + (([1].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P4 m) baseOffsetQ7 + ([1].map (fun l => h7LocQ7 (ptDiv0Q7 .P4 m) (rlineWDiv l))).sum - ([(.P2, (1 : ℤ)), (.P5, (1 : ℤ))].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 (t3P4_B3 j)) + h7LocQ7 (ptDiv0Q7 .P4 m) ⟨tinyDiv [(t3P4_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases toModSer5_t3PwQv .P4 0 t3P4_g5 t3P4_invD5 (by decide +kernel) (by intro k; fin_cases k <;> decide +kernel) t3P4_pw5 t3P4_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hPw5, hQv5⟩
  rcases certify_chowVA0 (t3PwPS .P4 0) (t3QvPS .P4 0) t3P4_pw5 t3P4_qv5 t3P4_invDisc5 t3P4_va5 hPw5 hQv5 (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hD_u, hVA5, hVA_all⟩
  let vA := chowVA 0 (t3PwPS .P4 0) (t3QvPS .P4 0) (fun _ h => by omega) hD_u (fun _ _ h => by omega)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P4 0 (t3PwPS .P4 0) vA t3P4_pw5 t3P4_va5 hPw5 hVA5
    (fun m _ => ⟨(hVA_all m).1, fun _ _ => trivial⟩) (t3QvPS .P4 0) (fun m _ => (hVA_all m).2) [1] [(.P2, 1), (.P5, 1)] t3P4_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t3P4_e0 t3P4_b t3P4_he0_R t3P4_hb_R t3P4_M5 t3P4_rhs5 t3P4_beta5 t3P4_fA5
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P4_mon t3P4_hmon]; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P4_mon t3P4_hmon]; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t3P4_M5 t3P4_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(3, 0, 0), by decide⟩, by decide⟩
    t3P4_m4 t3P4_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [1] [(.P2, 1), (.P5, 1)] (t3P4_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t3_chow_poly_spec .P4 0 m) (t3P4_disj m E hE).1 (t3P4_disj m E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩
/-! ### Secant-Line `tanRes` `secP4` (`P4`, `A=P1`, `S1=P3`, `S2=P5`) -/
private def secP4_Lsec5 : Stage2.V 1 ModSer5 := Stage2.linFormV1 ⟨1, 2, 1, 0, 2⟩ ⟨0, 0, 0, 0, 0⟩ ⟨16806, 0, 0, 0, 0⟩
private def secP4_lsecP0_5 : ModSer5 := ⟨1, 2, 1, 0, 2⟩
private def secP4_ltanA_5 : ModSer5 := ⟨2, 4, 16797, 16775, 16772⟩
private def secP4_s5_1 : ModSer5 := ⟨0, 4, 16793, 200, 14123⟩
private def secP4_s5_2 : ModSer5 := ⟨0, 16798, 8, 16603, 2679⟩
private lemma secP4_hLsec5 (e : Stage2.ReducedMon 1) :
    toModSer5 (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0)
      (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS e) = secP4_Lsec5 e := by
  rcases toModSer5_coords .P4 with ⟨hx, hy, hz⟩
  have hA : toModSer5 (PowerSeries.C (diskSpec .P1).x0) = ModSer5.ofConst (diskX5 .P1).c0 ∧ toModSer5 (PowerSeries.C (diskSpec .P1).y0) = ModSer5.ofConst (diskY5 .P1).c0 ∧ toModSer5 (PowerSeries.C (diskSpec .P1).z0) = ModSer5.ofConst (diskZ5 .P1).c0 := by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P1).1
      change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P1).coeff0_coords.1] at h0
      apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
    · have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P1).2.1
      change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P1).coeff0_coords.2.1] at h0
      apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
    · have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P1).2.2
      change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P1).coeff0_coords.2.2] at h0
      apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  unfold secLineV1 secP4_Lsec5
  rw [show toModSer5 (Stage2.linFormV1 _ _ _ e) = Stage2.linFormV1 (toModSer5 _) (toModSer5 _) (toModSer5 _) e from congrFun (mapV_linFormV1 toModSer5 _ _ _) e]
  simp only [map_sub, map_mul, hA.1, hA.2.1, hA.2.2, hx, hy, hz]; revert e; decide +kernel
private lemma secP4_hlsecP0 :
    toModSer5 ((PowerSeries.C (diskSpec .P1).y0) * (diskSpec .P4).zPS - (PowerSeries.C (diskSpec .P1).z0) * (diskSpec .P4).yPS) = secP4_lsecP0_5 := by
  rcases toModSer5_coords .P4 with ⟨_, hy, hz⟩
  have hyA : toModSer5 (PowerSeries.C (diskSpec .P1).y0) = ModSer5.ofConst (diskY5 .P1).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P1).2.1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P1).coeff0_coords.2.1] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  have hzA : toModSer5 (PowerSeries.C (diskSpec .P1).z0) = ModSer5.ofConst (diskZ5 .P1).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P1).2.2
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P1).coeff0_coords.2.2] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  simp only [map_sub, map_mul, hyA, hzA, hy, hz]; decide +kernel
private lemma secP4_hltanA :
    toModSer5 ((PowerSeries.C (diskSpec .P1).x0) * qfDx (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS +
      (PowerSeries.C (diskSpec .P1).y0) * qfDy (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS +
      (PowerSeries.C (diskSpec .P1).z0) * qfDz (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) = secP4_ltanA_5 := by
  rcases toModSer5_coords .P4 with ⟨hx, hy, hz⟩
  have hxA : toModSer5 (PowerSeries.C (diskSpec .P1).x0) = ModSer5.ofConst (diskX5 .P1).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P1).1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P1).coeff0_coords.1] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  have hyA : toModSer5 (PowerSeries.C (diskSpec .P1).y0) = ModSer5.ofConst (diskY5 .P1).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P1).2.1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P1).coeff0_coords.2.1] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  have hzA : toModSer5 (PowerSeries.C (diskSpec .P1).z0) = ModSer5.ofConst (diskZ5 .P1).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P1).2.2
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P1).coeff0_coords.2.2] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  simp only [qfDx, qfDy, qfDz, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hxA, hyA, hzA, hx, hy, hz]; decide +kernel
private theorem secP4_cert :
    let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
    ∃ (m0_1 m0_2 : ℤ_[7])
      (h0_1 : evalPS (7 * m0_1) (dvd_mul_right 7 m0_1) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P3) = 0)
      (h1_1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_1 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P3))) ≠ 0)
      (h0_2 : evalPS (7 * m0_2) (dvd_mul_right 7 m0_2) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P5) = 0)
      (h1_2 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_2 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P5))) ≠ 0),
      PadicInt.toZModPow 4 m0_1 = (0 : ZMod (7 ^ 4)) ∧
      PadicInt.toZModPow 4 m0_2 = (0 : ZMod (7 ^ 4)) ∧
      toModSer5 (henselRootPSFrom 1 LsecPS .P3 m0_1 h0_1 h1_1) = secP4_s5_1 ∧
      toModSer5 (henselRootPSFrom 1 LsecPS .P5 m0_2 h0_2 h1_2) = secP4_s5_2 ∧
      ∀ (m : ℤ_[7]),
        (qcHessPrim (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2 : ℚ_[7]) ≠ 0 →
        (qfDx (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2 : ℚ_[7]) ≠ 0 →
        let m1 := m0_1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P3 m0_1 h0_1 h1_1)
        let m2 := m0_2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P5 m0_2 h0_2 h1_2)
        let p := diskParam .P4 m
        let lsecP0m := (diskSpec .P1).y0 * p.2.2 - (diskSpec .P1).z0 * p.2.1
        let ltanAm := (diskSpec .P1).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P1).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P1).z0 * qfDz p.1 p.2.1 p.2.2
        PadicInt.toZMod lsecP0m ≠ 0 ∧ PadicInt.toZMod ltanAm ≠ 0 ∧
        PadicInt.toZModPow 5 lsecP0m = evalModSer5AtSevenMul secP4_lsecP0_5 (PadicInt.toZModPow 5 m) ∧
        PadicInt.toZModPow 5 ltanAm = evalModSer5AtSevenMul secP4_ltanA_5 (PadicInt.toZModPow 5 m) ∧
        mod5To4 (PadicInt.toZModPow 5 m1) = mod5To4 (henselM5 0 secP4_s5_1 (PadicInt.toZModPow 5 m)) ∧
        mod5To4 (PadicInt.toZModPow 5 m2) = mod5To4 (henselM5 0 secP4_s5_2 (PadicInt.toZModPow 5 m)) ∧
        Disjoint (ptDiv0Q7 .P4 m).1.support (subD0Q7 2 (tanResDivQ7 .P4 m) (degDiv_tanResDivQ7 .P4 m)).1.support ∧
        h7LocQ7 (ptDiv0Q7 .P4 m) (subD0Q7 2 (tanResDivQ7 .P4 m) (degDiv_tanResDivQ7 .P4 m)) =
          log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) / (ltanAm : ℚ_[7]) ^ 2) /
                (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (lsecP0m : ℚ_[7]) ^ 2)) +
          2 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P1) +
          2 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P3) + 2 * h7LocQ7 (ptDiv0Q7 .P4 m) ⟨tinyDiv [(.P3, m1, 0)], degDiv_tinyDiv _⟩ +
          2 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P5) + 2 * h7LocQ7 (ptDiv0Q7 .P4 m) ⟨tinyDiv [(.P5, m2, 0)], degDiv_tinyDiv _⟩ +
          h7LocQ7 (ptDiv0Q7 .P4 m) baseOffsetQ7 :=
  secant_tanRes_cert .P4 .P1 .P3 .P5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    secP4_Lsec5 secP4_hLsec5 secP4_lsecP0_5 secP4_ltanA_5 secP4_hlsecP0 secP4_hltanA
    (by decide) (by decide) (by dsimp only [diskSpec]; decide +kernel)
    0 0 secP4_s5_1 secP4_s5_2 rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def zrA_P4_F : Stage2.V 3 ℤ := mkV3 (-1) 4 (-1) (-4) (-1) 4 1 1 (-4) 1
private def zrA_P4_pw0 : Fin 3 → ℚ := ![((7 : ℚ) / 31), ((-23 : ℚ) / 31), ((1 : ℚ) / 31)]
private def zrA_P4_qv0 : Fin 3 → ℚ := ![((1 : ℚ) / 31), ((-22 : ℚ) / 31), ((45 : ℚ) / 31)]
private def zrA_P4_vA0 : Fin 3 → ℚ := ![((-13 : ℚ) / 68), ((3 : ℚ) / 17), ((93 : ℚ) / 68)]
private lemma zrA_P4_divHom (E0 : Stage2.Div ℚ_[7])
    (hE0 : IsChowWDiv 3 E0 (t2DenW (diskParam .P4 0).1 (diskParam .P4 0).2.1 (diskParam .P4 0).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P4 0).1 (diskParam .P4 0).2.1 (diskParam .P4 0).2.2))
    (hFQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P4_F) ≠ 0) :
    Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P4_F)) hFQ =
      E0 + ([(.P2, 4), (.P4, 4), (.P6, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum := by
  rcases toTruncSerQ7_t2PwQv_mul .P4 0 (TruncSerQ.trunc (by decide : 1 ≤ 5) 1) (TruncSerQ.trunc (by decide : 1 ≤ 5) (TruncSerQ.lin 5 1)) (TruncSerQ.trunc (by decide : 1 ≤ 5) wQ5_P4) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 5) _ _ toTruncSerQ7_P4_5.1, toTruncSerQ7_trunc (by decide : 1 ≤ 5) _ _ toTruncSerQ7_P4_5.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 5) _ _ toTruncSerQ7_P4_5.2.2⟩ (![⟨![((7 : ℚ) / 31)]⟩, ⟨![((-23 : ℚ) / 31)]⟩, ⟨![((1 : ℚ) / 31)]⟩]) (![⟨![((1 : ℚ) / 31)]⟩, ⟨![((-22 : ℚ) / 31)]⟩, ⟨![((45 : ℚ) / 31)]⟩]) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel) with ⟨hPw1, hQv1⟩
  have hspec := t2_chow_poly_spec .P4 0 0
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT2ChowW (-t) 1 c (diskParam .P4 0).1 (diskParam .P4 0).2.1 (diskParam .P4 0).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := hspec; ⟨P, hP⟩
  have hcp :
      ∃ chowP : Polynomial (Polynomial ℚ_[7]),
        (∀ t c : ℚ_[7], qcT2ChowW (-t) 1 c (diskParam .P4 0).1 (diskParam .P4 0).2.1 (diskParam .P4 0).2.2 = (chowP.eval (Polynomial.C c)).eval t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ 3) * (qcT2ChowW (-t) 1 (0 : ℚ_[7]) (diskParam .P4 0).1 (diskParam .P4 0).2.1 (diskParam .P4 0).2.2 / t2DenW (diskParam .P4 0).1 (diskParam .P4 0).2.1 (diskParam .P4 0).2.2) = evalMonic (fun i => (zrA_P4_pw0 i : ℚ_[7])) t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (3 - 1)) * ((Polynomial.derivative chowP).eval (Polynomial.C (0 : ℚ_[7]))).eval t / t2DenW (diskParam .P4 0).1 (diskParam .P4 0).2.1 (diskParam .P4 0).2.2 = evalQuot (fun i => (zrA_P4_qv0 i : ℚ_[7])) t) := by
    rcases hspec with ⟨P, h1, h2, h3⟩
    have hevP : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t2PwPS .P4 0 i) : ℚ_[7]) = (zrA_P4_pw0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by decide⟩) (hPw1 i)).trans (by change ((((![⟨![((7 : ℚ) / 31)]⟩, ⟨![((-23 : ℚ) / 31)]⟩, ⟨![((1 : ℚ) / 31)]⟩] : Fin 3 → TruncSerQ 1) i).coeff ⟨0, by decide⟩ : ℚ) : ℚ_[7]) = _; congr 1; clear * - i; revert i; decide +kernel)
    have hevQ : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t2QvPS .P4 0 i) : ℚ_[7]) = (zrA_P4_qv0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by decide⟩) (hQv1 i)).trans (by change ((((![⟨![((1 : ℚ) / 31)]⟩, ⟨![((-22 : ℚ) / 31)]⟩, ⟨![((45 : ℚ) / 31)]⟩] : Fin 3 → TruncSerQ 1) i).coeff ⟨0, by decide⟩ : ℚ) : ℚ_[7]) = _; congr 1; clear * - i; revert i; decide +kernel)
    exact ⟨P, h1, fun t => (h2 t).trans (by congr 1; funext i; exact hevP i), fun t => (h3 t).trans (by congr 1; funext i; exact hevQ i)⟩
  refine divHom_zeroRes_v3_eq (by omega) 0 E0 _ _ hE0 zrA_P4_pw0 zrA_P4_qv0 zrA_P4_vA0 hcp
    (by decide +kernel) (by funext i; fin_cases i <;> decide +kernel) zrA_P4_F hFQ
    (by dsimp only; funext i; fin_cases i <;> decide +kernel) [(.P2, 4), (.P4, 4), (.P6, 1)] (by decide) (by decide) (by decide) ?_
  intro bk hbk
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P2 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P4 .P2 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P2 4 (by omega) (TruncSerQ.trunc (by decide : 4 ≤ 6) 1) (TruncSerQ.trunc (by decide : 4 ≤ 6) (TruncSerQ.lin 6 1)) (TruncSerQ.trunc (by decide : 4 ≤ 6) wQ6_P2) ⟨toTruncSerQ7_trunc (by decide : 4 ≤ 6) _ _ toTruncSerQ7_P2_6.1, toTruncSerQ7_trunc (by decide : 4 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1, toTruncSerQ7_trunc (by decide : 4 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2⟩ zrA_P4_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P2 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P4 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P4 .P4 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P4 4 (by omega) (TruncSerQ.trunc (by decide : 4 ≤ 5) 1) (TruncSerQ.trunc (by decide : 4 ≤ 5) (TruncSerQ.lin 5 1)) (TruncSerQ.trunc (by decide : 4 ≤ 5) wQ5_P4) ⟨toTruncSerQ7_trunc (by decide : 4 ≤ 5) _ _ toTruncSerQ7_P4_5.1, toTruncSerQ7_trunc (by decide : 4 ≤ 5) _ _ toTruncSerQ7_P4_5.2.1, toTruncSerQ7_trunc (by decide : 4 ≤ 5) _ _ toTruncSerQ7_P4_5.2.2⟩ zrA_P4_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P4 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_singleton.mp hbk with rfl
  have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P6 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P6 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P4 .P6 0 0 0 (by decide +kernel)))
  have hord := pt_le_divHom_truncN_d .P6 1 (by omega) (TruncSerQ.trunc (by decide : 1 ≤ 4) 1) (TruncSerQ.trunc (by decide : 1 ≤ 4) wQ4_P6) (TruncSerQ.trunc (by decide : 1 ≤ 4) (TruncSerQ.lin 4 ((2 : ℚ) / 5))) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 4) _ _ toTruncSerQ7_P6_4.1, toTruncSerQ7_trunc (by decide : 1 ≤ 4) _ _ toTruncSerQ7_P6_4.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 4) _ _ toTruncSerQ7_P6_4.2.2⟩ zrA_P4_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P6 0))
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
  dsimp only; rw [hE0_0, zero_add]; exact hord

private lemma p4_uConst_lead
    (hA : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P4_F) ≠ 0)
    (hL1 : Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (1 : ℚ) 1 1) ≠ 0)
    (hL0 : Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (0 : ℚ) 1 3) ≠ 0)
    (hZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 ≠ 0)
    (hY2 : Stage2.mapV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 ≠ 0)
    (hXmZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0)
    (hXmYmZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 ≠ 0) :
    let u :=
      (Stage2.toFuncFieldUnit 3 _ hA) ^ (-9 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hL1) ^ (27 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hL0) ^ (-39 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hZ) ^ (9 : ℤ) *
      (Stage2.toFuncFieldUnit 2 _ hY2) ^ (7 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hXmZ) ^ (8 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hXmYmZ) ^ (8 : ℤ)
    Disjoint (Stage2.divFuncRaw u).support (baseDiv0Q7 .P4).1.support ∧
    h7LocQ7 (baseDiv0Q7 .P4) (Stage2.divFunc u) = log7 ((7625597484987 : ℚ_[7]) / 2417851639229258349412352) := by
  intro u
  have hzP4 : ∀ j : Fin 5, j.1 < 0 → wQ5_P4.coeff j = 0 := by decide
  have hzP4r : wQ5_P4.coeff ⟨0, by decide⟩ = (1 : ℚ) := by decide
  have hA_P4 := hasLeadAt_of_truncQ .P4 1 (TruncSerQ.lin 5 1) wQ5_P4 toTruncSerQ7_P4_5 0 (by decide) 1 (by norm_num) hzP4 hzP4r _ hA 4 (by decide) 4 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hL1_P4 := hasLeadAt_of_truncQ .P4 1 (TruncSerQ.lin 5 1) wQ5_P4 toTruncSerQ7_P4_5 0 (by decide) 1 (by norm_num) hzP4 hzP4r _ hL1 0 (by decide) 3 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hL0_P4 := hasLeadAt_of_truncQ .P4 1 (TruncSerQ.lin 5 1) wQ5_P4 toTruncSerQ7_P4_5 0 (by decide) 1 (by norm_num) hzP4 hzP4r _ hL0 0 (by decide) 4 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hZ_P4 := hasLeadAt_of_truncQ .P4 1 (TruncSerQ.lin 5 1) wQ5_P4 toTruncSerQ7_P4_5 0 (by decide) 1 (by norm_num) hzP4 hzP4r certLineZ_V1 hZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hY2_P4 := hasLeadAt_of_truncQ .P4 1 (TruncSerQ.lin 5 1) wQ5_P4 toTruncSerQ7_P4_5 0 (by decide) 1 (by norm_num) hzP4 hzP4r certConicY2mXZ_V2 hY2 4 (by decide) (-2) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmZ_P4 := hasLeadAt_of_truncQ .P4 1 (TruncSerQ.lin 5 1) wQ5_P4 toTruncSerQ7_P4_5 0 (by decide) 1 (by norm_num) hzP4 hzP4r certLineXmZ_V1 hXmZ 1 (by decide) (-2) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmYmZ_P4 := hasLeadAt_of_truncQ .P4 1 (TruncSerQ.lin 5 1) wQ5_P4 toTruncSerQ7_P4_5 0 (by decide) 1 (by norm_num) hzP4 hzP4r certLineXmYmZ_V1 hXmYmZ 0 (by decide) (-1) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hzP0 : ∀ j : Fin 4, j.1 < 2 → wQ4_P0.coeff j = 0 := by decide
  have hzP0r : wQ4_P0.coeff ⟨2, by decide⟩ = (1 : ℚ) := by decide
  have hA_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r _ hA 0 (by decide) (-1) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hL1_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r _ hL1 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hL0_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r _ hL0 1 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineZ_V1 hZ 2 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hY2_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certConicY2mXZ_V2 hY2 3 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineXmZ_V1 hXmZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmYmZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineXmYmZ_V1 hXmYmZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have huP4 : HasLeadAt .P4 u 0 ((-7625597484987 : ℚ_[7]) / 2417851639229258349412352) := by
    convert ((((((hA_P4.zpow (-9)).mul (hL1_P4.zpow 27)).mul (hL0_P4.zpow (-39))).mul (hZ_P4.zpow 9)).mul (hY2_P4.zpow 7)).mul (hXmZ_P4.zpow 8)).mul (hXmYmZ_P4.zpow 8) using 1
    · norm_num
    · simp only [zpow_neg, zpow_ofNat, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one]; norm_num
  have huP0 : HasLeadAt .P0 u 0 (-1 : ℚ_[7]) := by
    convert ((((((hA_P0.zpow (-9)).mul (hL1_P0.zpow 27)).mul (hL0_P0.zpow (-39))).mul (hZ_P0.zpow 9)).mul (hY2_P0.zpow 7)).mul (hXmZ_P0.zpow 8)).mul (hXmYmZ_P0.zpow 8) using 1
    · norm_num
    · simp only [zpow_neg, zpow_ofNat, Rat.cast_neg, Rat.cast_one]; norm_num
  rcases h7LocQ7_baseDiv0_divFunc_of_hasLeadAt .P4 u _ _ huP4 huP0 with ⟨hd, hl⟩
  refine ⟨hd, ?_⟩
  rw [hl]; congr 1; norm_num

private def p4_f4_Q2 : TruncSerQ 2 := ⟨![0, (-4 : ℚ)]⟩
private def p4_f4_M5 : ModSerN 5 := ⟨![0, 16803, 16795, 11, 68]⟩
private def p4_xmz_Q2 : TruncSerQ 2 := ⟨![0, (-2 : ℚ)]⟩
private def p4_xmz_M5 : ModSerN 5 := ⟨![0, 16805, 16806, 0, 16805]⟩
private def p4_xmyz_5 : ModSer5 := ⟨16806, 16804, 16806, 0, 16805⟩
private def p4_g5_5 : ModSer5 := ⟨16801, 16780, 16793, 143, 422⟩
private def p4_z_5 : ModSer5 := ⟨1, 2, 1, 0, 2⟩
private def p4_l1_5 : ModSer5 := ⟨3, 3, 1, 0, 2⟩
private def p4_l0_5 : ModSer5 := ⟨4, 7, 3, 0, 6⟩
private def p4_f3Q_5 : ModSer5 := ⟨2102, 2134, 13525, 7741, 5722⟩
private def p4_f3P0_5 : ModSer5 := ⟨9980, 8691, 10997, 1080, 12184⟩
private def p4_pU1_2 : ModSerN 2 := ⟨![11133, 7242]⟩
private def p4_qU1_2 : ModSerN 2 := ⟨![8810, 606]⟩
private def p4_pU2_2 : ModSerN 2 := ⟨![6333, 119]⟩
private def p4_qU2_2 : ModSerN 2 := ⟨![8399, 16652]⟩

private lemma p4_f4_Q2_eq : toTruncSerQ7Hom 2 (qcF4Prim (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) = truncSerQToQ7 2 p4_f4_Q2 := by
  have hx := toTruncSerQ7_trunc (by decide : 2 ≤ 5) _ _ toTruncSerQ7_P4_5.1
  have hy := toTruncSerQ7_trunc (by decide : 2 ≤ 5) _ _ toTruncSerQ7_P4_5.2.1
  have hz := toTruncSerQ7_trunc (by decide : 2 ≤ 5) _ _ toTruncSerQ7_P4_5.2.2
  have h : toTruncSerQ7Hom 2 (qcF4Prim (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) =
      truncSerQToQ7 2 (qcF4Prim (TruncSerQ.trunc (by decide : 2 ≤ 5) 1) (TruncSerQ.trunc (by decide : 2 ≤ 5) (TruncSerQ.lin 5 1)) (TruncSerQ.trunc (by decide : 2 ≤ 5) wQ5_P4)) := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  rw [h]; congr 1; dsimp only [qcF4Prim]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p4_f4_M5_eq : toModSerN 5 (qcF4Prim (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) = p4_f4_M5 := by
  rcases toModSer5_coords .P4 with ⟨hx, hy, hz⟩
  have h5 : toModSer5 (qcF4Prim (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) = qcF4Prim (diskX5 .P4) (diskY5 .P4) (diskZ5 .P4) := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  rw [toModSerN5_of_toModSer5 h5]; apply modSerN_eq_of_coeff; decide +kernel

private lemma p4_xmz_Q2_eq : toTruncSerQ7Hom 2 ((diskSpec .P4).xPS - (diskSpec .P4).zPS) = truncSerQToQ7 2 p4_xmz_Q2 := by
  have hx := toTruncSerQ7_trunc (by decide : 2 ≤ 5) _ _ toTruncSerQ7_P4_5.1
  have hz := toTruncSerQ7_trunc (by decide : 2 ≤ 5) _ _ toTruncSerQ7_P4_5.2.2
  rw [map_sub, hx, hz, ← map_sub]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p4_xmz_M5_eq : toModSerN 5 ((diskSpec .P4).xPS - (diskSpec .P4).zPS) = p4_xmz_M5 := by
  rcases toModSer5_coords .P4 with ⟨hx, _, hz⟩
  rw [toModSerN5_of_toModSer5 (show toModSer5 ((diskSpec .P4).xPS - (diskSpec .P4).zPS) = diskX5 .P4 - diskZ5 .P4 by simp only [map_sub, hx, hz])]
  apply modSerN_eq_of_coeff; decide +kernel

private def p4Base49 (B : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (h7BaseDiv0BaseAlt5 B .P4) + h7TinyBaseAlt49 B .P4 y

private def p4Tiny49 (B : Disk11) (m49 : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  h7TinyBaseAlt49 .P4 B m49 - h7TinyBaseAlt49 .P0 B m49

private def p4Off49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (h7BaseDiv0BaseOffset5 .P4) + h7TinyBaseOffset49 .P4 y

private def p4W49 (k : Fin 3) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (baseHeightW5 .P4 k) + h7TinyW49 k .P4 y

private def p4H1_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  -globalQ1Disk49 .P4 y +
  log7Mod49 ((mod5To49 (p4_pU1_2.coeff 0) + 7 * mod5To49 (p4_pU1_2.coeff 1) * y) *
    (mod5To49 (p4_qU1_2.coeff 0) + 7 * mod5To49 (p4_qU1_2.coeff 1) * y)⁻¹) +
  4 * p4Off49 y + 2 * p4Base49 .P1 y + 5 * p4Base49 .P3 y + 2 * p4Base49 .P5 y -
  3 * p4Base49 .V0 y - 3 * p4Base49 .V2 y -
  3 * (p4Tiny49 .V0 (henselM49 (t2P4_m4 0) (t2P4_s5 0) y) +
       p4Tiny49 .V2 (henselM49 (t2P4_m4 1) (t2P4_s5 1) y) +
       p4Tiny49 .P5 (henselM49 (t2P4_m4 2) (t2P4_s5 2) y)) +
  2 * (p4Tiny49 .P3 (henselM49 0 secP4_s5_1 y) +
       p4Tiny49 .P5 (henselM49 0 secP4_s5_2 y))

private def p4H2_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  -globalQ2Disk49 .P4 y +
  log7Mod49 ((mod5To49 (p4_pU2_2.coeff 0) + 7 * mod5To49 (p4_pU2_2.coeff 1) * y) *
    (mod5To49 (p4_qU2_2.coeff 0) + 7 * mod5To49 (p4_qU2_2.coeff 1) * y)⁻¹) -
  p4W49 0 y - p4Base49 .P1 y - p4Base49 .P2 y - 2 * p4Base49 .P3 y +
  2 * p4Base49 .V0 y + p4Base49 .V1 y + 2 * p4Base49 .V2 y +
  (p4Tiny49 .V0 (henselM49 (t3P4_m4 0) (t3P4_s5 0) y) +
   p4Tiny49 .V1 (henselM49 (t3P4_m4 1) (t3P4_s5 1) y) +
   p4Tiny49 .V2 (henselM49 (t3P4_m4 2) (t3P4_s5 2) y)) +
  (p4Tiny49 .V0 (henselM49 (t2P4_m4 0) (t2P4_s5 0) y) +
   p4Tiny49 .V2 (henselM49 (t2P4_m4 1) (t2P4_s5 1) y) +
   p4Tiny49 .P5 (henselM49 (t2P4_m4 2) (t2P4_s5 2) y))

private lemma p4_uniq_mod49 (y : ZMod (7 ^ 2)) (h : 3 * p4H1_49 y = 0 ∧ p4H2_49 y = 0) : mod49To7 y = 0 := by
  revert y h; decide +kernel

private lemma p4_g1_diff_mod49 : 3 * p4H1_49 1 - 3 * p4H1_49 (-1) = 7 * (2 * (1 : ZMod (7 ^ 2))) := by
  decide +kernel

private lemma p4_subD0_T2_eq (m : ℤ_[7]) (T2_div : Stage2.Div ℚ_[7]) (hdeg : Stage2.degDiv T2_div = 3)
    (mB2 : Fin 3 → ℤ_[7])
    (hsplit : T2_div = ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t2P4_B3 j) (mB2 j))) 1) :
    Disjoint (ptDiv0Q7 .P4 m).1.support (subD0Q7 3 T2_div hdeg).1.support ∧
    h7LocQ7 (ptDiv0Q7 .P4 m) (subD0Q7 3 T2_div hdeg) =
      ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 (t2P4_B3 j)) +
        h7LocQ7 (ptDiv0Q7 .P4 m) ⟨tinyDiv [(t2P4_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩) := by
  have heq : subD0Q7 3 T2_div hdeg =
      ∑ j : Fin 3, (baseAltQ7 (t2P4_B3 j) + ⟨tinyDiv [(t2P4_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩) := by
    apply Subtype.ext; change T2_div - (3 : ℤ) • D0_altQ7 = _
    rw [hsplit]; ext v
    simp only [Fin.sum_univ_three, AddSubgroup.coe_add, baseAltQ7, tinyDiv, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, add_zero]; ring
  have hd : ∀ j : Fin 3, Disjoint (ptDiv0Q7 .P4 m).1.support
      (baseAltQ7 (t2P4_B3 j) + ⟨tinyDiv [(t2P4_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩).1.support := fun j =>
    disjoint_support_add
      (disjoint_ptDiv0Q7_baseAltQ7 .P4 (t2P4_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) m)
      (disjoint_ptDiv0Q7_tinyDiv1 .P4 (t2P4_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) m (mB2 j))
  rw [heq, Fin.sum_univ_three, Fin.sum_univ_three]
  have hd01 := disjoint_support_add (hd 0) (hd 1)
  refine ⟨disjoint_support_add hd01 (hd 2), ?_⟩
  rw [h7LocQ7_add_right hd01 (hd 2), h7LocQ7_add_right (hd 0) (hd 1),
    h7LocQ7_add_right (disjoint_ptDiv0Q7_baseAltQ7 .P4 (t2P4_B3 0) (by decide) (by decide) m) (disjoint_ptDiv0Q7_tinyDiv1 .P4 (t2P4_B3 0) (by decide) (by decide) m (mB2 0)),
    h7LocQ7_add_right (disjoint_ptDiv0Q7_baseAltQ7 .P4 (t2P4_B3 1) (by decide) (by decide) m) (disjoint_ptDiv0Q7_tinyDiv1 .P4 (t2P4_B3 1) (by decide) (by decide) m (mB2 1)),
    h7LocQ7_add_right (disjoint_ptDiv0Q7_baseAltQ7 .P4 (t2P4_B3 2) (by decide) (by decide) m) (disjoint_ptDiv0Q7_tinyDiv1 .P4 (t2P4_B3 2) (by decide) (by decide) m (mB2 2))]

-- Separate H2 mod 49 lemma for P4!
private lemma p4_H2_zero (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2))
    (h2 : qcH2 .P4 m T2_div T3_div hT2.deg hT3.deg = 0) :
    p4H2_49 (mod5To49 (PadicInt.toZModPow 5 m)) = 0 := by
  rcases t2P4_direct_cert with ⟨m0_2, h0_2, h1_2, hm4_2, hs5_2, hT2_all⟩
  rcases t3P4_cert with ⟨vA3, hM3, m0_3, h0_3, h1_3, hfA3_5, hm4_3, hs5_3, hT3_all⟩
  let fA3 := chowMovingF 0 (t3PwPS .P4 0) vA3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P4_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P4_b s)) hM3
  rcases toModSer5_coords .P4 with ⟨hx5, hy5, hz5⟩
  let f3QPS := Stage2.evalV 3 fA3 (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
  let f3P0PS := Stage2.evalV 3 fA3 1 0 0
  let g5PS := qcG5Prim (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
  let xmyzPS := (diskSpec .P4).xPS - (diskSpec .P4).yPS - (diskSpec .P4).zPS
  let l1PS := (diskSpec .P4).xPS + (diskSpec .P4).yPS + (diskSpec .P4).zPS
  have hf3Q_5 : toModSer5 f3QPS = p4_f3Q_5 := by
    dsimp only [f3QPS]; rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA3 = t3P4_fA5 from funext hfA3_5, hx5, hy5, hz5]; decide +kernel
  have hf3P0_5 : toModSer5 f3P0PS = p4_f3P0_5 := by
    dsimp only [f3P0PS]; rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA3 = t3P4_fA5 from funext hfA3_5, map_one, map_zero]; decide +kernel
  have hg5_5 : toModSer5 g5PS = p4_g5_5 := by
    simp only [g5PS, qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hx5, hy5, hz5]; decide +kernel
  have hxmyz_5 : toModSer5 xmyzPS = p4_xmyz_5 := by simp only [xmyzPS, map_sub, hx5, hy5, hz5]; decide +kernel
  have hL1_5 : toModSer5 l1PS = p4_l1_5 := by simp only [l1PS, map_add, hx5, hy5, hz5]; decide +kernel
  have hz_5 : toModSer5 (diskSpec .P4).zPS = p4_z_5 := by rw [hz5]; decide +kernel
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p4_f4_Q2 p4_f4_Q2_eq (by decide) p4_f4_M5 p4_f4_M5_eq (by decide) with
    ⟨hf4_lt, hqF4_u, hqF4_M4, _, hf4_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p4_xmz_Q2 p4_xmz_Q2_eq (by decide) p4_xmz_M5 p4_xmz_M5_eq (by decide) with
    ⟨hxmz_lt, hqXmZ_u, hqXmZ_M4, _, hxmz_ev⟩
  let qF4 := divXPowPS 1 _ hf4_lt
  let qXmZ := divXPowPS 1 _ hxmz_lt
  let pU2 := -(f3P0PS * l1PS * qXmZ * g5PS * xmyzPS)
  let qU2 := f3QPS * qF4 * (diskSpec .P4).zPS
  have hpU2_M2 : toModSerN 2 pU2 = p4_pU2_2 := by
    dsimp only [pU2, qXmZ]
    simp only [map_neg, map_mul, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf3P0_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hL1_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 4) hqXmZ_M4,
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hg5_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hxmyz_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU2_M2 : toModSerN 2 qU2 = p4_qU2_2 := by
    dsimp only [qU2, qF4]
    simp only [map_mul, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf3Q_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 4) hqF4_M4,
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hz_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU2) = p4_pU2_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hpU2_M2
    rw [hc]; decide
  have hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU2) = p4_qU2_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hqU2_M2
    rw [hc]; decide
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let p := diskParam .P4 m
  have h7m_ne : ((7 * m : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
  have hne_u : ∀ (q : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0 →
      (ev q : ℚ_[7]) ≠ 0 := fun q hq h0 =>
    hq (by rw [← toZMod_evalPS (dvd_mul_right 7 m) q, PadicInt.coe_eq_zero.mp h0, map_zero])
  have hf3Q_u : PadicInt.toZMod (PowerSeries.constantCoeff f3QPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f3QPS).c0 ≠ 0; rw [hf3Q_5]; decide
  have hf3P0_u : PadicInt.toZMod (PowerSeries.constantCoeff f3P0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f3P0PS).c0 ≠ 0; rw [hf3P0_5]; decide
  have hg5_u : PadicInt.toZMod (PowerSeries.constantCoeff g5PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 g5PS).c0 ≠ 0; rw [hg5_5]; decide
  have hxmyz_u : PadicInt.toZMod (PowerSeries.constantCoeff xmyzPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 xmyzPS).c0 ≠ 0; rw [hxmyz_5]; decide
  have hz_u : PadicInt.toZMod (PowerSeries.constantCoeff (diskSpec .P4).zPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 (diskSpec .P4).zPS).c0 ≠ 0; rw [hz_5]; decide
  let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 (fPwCubicPS .P4 0) (t2P4_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
  let mB3 : Fin 3 → ℤ_[7] := fun j => m0_3 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA3 (t3P4_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
  rcases p4_subD0_T2_eq m T2_div hT2.deg mB2 (hT2_all m T2_div hT2).1 with ⟨hd_T2, hv_T2⟩
  rcases hT3_all m hm T3_div hT3 (hne_u f3QPS hf3Q_u) (hne_u f3P0PS hf3P0_u) with ⟨_, hd_T3, hv_T3⟩
  rcases h7LocQ7_ptDiv0_baseAlt_P4_move m hm with ⟨hd_P4, hv_P4⟩
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .P4 .P1 (by decide) (by decide) m
  have hd_P2 := disjoint_ptDiv0Q7_baseAltQ7 .P4 .P2 (by decide) (by decide) m
  have hd_2P2 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P2
  have hd_2P4 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P4
  have hd_a := disjoint_support_sub hd_T3 hd_T2
  have hd_b := disjoint_support_sub hd_a hd_P1
  have hd_c := disjoint_support_add hd_b hd_2P2
  have h2' := h2; unfold qcH2 at h2'
  rw [Eclean2Q7_eq, h7LocQ7_sub_right hd_c hd_2P4, h7LocQ7_add_right hd_b hd_2P2,
    h7LocQ7_sub_right hd_a hd_P1, h7LocQ7_sub_right hd_T3 hd_T2,
    h7LocQ7_zsmul_right 2 hd_P2, h7LocQ7_zsmul_right 2 hd_P4, hv_T3, hv_T2, hv_P4] at h2'
  have hlog_comb :
      -log7 (((ev f3QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7])) +
      2 * log7 (((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7])) +
      log7 (qcPsi2Q7 .P4 m) =
      log7 ((ev pU2 : ℚ_[7]) / (ev qU2 : ℚ_[7])) := by
    have hl1_ne : ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P4 m
    have hf3Q_ne := hne_u f3QPS hf3Q_u; have hf3P0_ne := hne_u f3P0PS hf3P0_u
    have hg5_ne := hne_u g5PS hg5_u; have hxmyz_ne := hne_u xmyzPS hxmyz_u; have hz_ne := hne_u (diskSpec .P4).zPS hz_u
    have hqF4_ne := hne_u qF4 hqF4_u; have hqXmZ_ne := hne_u qXmZ hqXmZ_u
    have hL1_ev : ev l1PS = p.1 + p.2.1 + p.2.2 := by simp only [ev, p, l1PS, map_add]; rfl
    have hL1_coe : ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) = (p.1 : ℚ_[7]) + p.2.1 + p.2.2 := by simp
    have hev_xmz : p.1 - p.2.2 = ev ((diskSpec .P4).xPS - (diskSpec .P4).zPS) := by simp only [ev, p, map_sub]; rfl
    have hp2N : ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) = -((ev g5PS : ℚ_[7]) * (ev xmyzPS : ℚ_[7])) := by
      have h : qcPsi2Num p.1 p.2.1 p.2.2 = -(ev g5PS * ev xmyzPS) := by
        simp only [ev, p, qcPsi2Num, g5PS, qcG5Prim, xmyzPS, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_neg, PadicInt.coe_mul]
    have hp2D : ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (qcF4Prim (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) : ℚ_[7]) *
        ((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) * (ev (diskSpec .P4).zPS : ℚ_[7]) := by
      have h : qcPsi2Den p.1 p.2.1 p.2.2 = ev (qcF4Prim (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) * (p.1 - p.2.2) * ev (diskSpec .P4).zPS := by
        simp only [ev, p, qcPsi2Den, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul]
    have hA_ne : ((ev f3QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf3Q_ne (pow_ne_zero 3 hl1_ne)) hf3P0_ne
    have hC_ne : ((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := by
      rw [hev_xmz, show ev ((diskSpec .P4).xPS - (diskSpec .P4).zPS) = (7 * m) ^ 1 * ev qXmZ from hxmz_ev m, PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqXmZ_ne) (hL1_coe.symm ▸ hl1_ne)
    have hD_ne : qcPsi2Q7 .P4 m ≠ 0 := by
      unfold qcPsi2Q7; dsimp only; change ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0
      rw [hp2N, hp2D, hev_xmz, show ev (qcF4Prim _ _ _) = (7 * m) ^ 1 * ev qF4 from hf4_ev m,
        show ev ((diskSpec .P4).xPS - (diskSpec .P4).zPS) = (7 * m) ^ 1 * ev qXmZ from hxmz_ev m]
      simp only [PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hg5_ne hxmyz_ne))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqF4_ne) (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqXmZ_ne)) hz_ne)
    have hpow2 : ∀ (x : ℚ_[7]), x ≠ 0 → (2 : ℤ_[7]) * log7 x = log7 (x ^ (2 : ℕ)) := fun x hx => by
      simpa using (log7_pow hx 2).symm
    rw [← log7_inv, hpow2 _ hC_ne, ← log7_mul (inv_ne_zero hA_ne) (pow_ne_zero 2 hC_ne),
      ← log7_mul (mul_ne_zero (inv_ne_zero hA_ne) (pow_ne_zero 2 hC_ne)) hD_ne]
    congr 1; unfold qcPsi2Q7; dsimp only
    change (((ev f3QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7]))⁻¹ * _ *
      (((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) = _
    rw [hp2N, hp2D, hev_xmz, show ev (qcF4Prim _ _ _) = (7 * m) ^ 1 * ev qF4 from hf4_ev m,
      show ev ((diskSpec .P4).xPS - (diskSpec .P4).zPS) = (7 * m) ^ 1 * ev qXmZ from hxmz_ev m, hL1_coe]
    simp only [pU2, qU2, map_neg, map_mul, hL1_ev, hL1_coe, PadicInt.coe_neg, PadicInt.coe_mul, PadicInt.coe_pow]
    exact (by
      intro v7m vl1 vf3Q vf3P0 vg5 vxmyz vz vqF4 vqXmZ
        (h1 : v7m ≠ 0) (h2 : vl1 ≠ 0) (h3 : vf3Q ≠ 0) (h4 : vf3P0 ≠ 0) (h5 : vg5 ≠ 0)
        (h6 : vxmyz ≠ 0) (h7 : vz ≠ 0) (h8 : vqF4 ≠ 0) (h9 : vqXmZ ≠ 0)
      field_simp :
      ∀ (v7m vl1 vf3Q vf3P0 vg5 vxmyz vz vqF4 vqXmZ : ℚ_[7]),
        v7m ≠ 0 → vl1 ≠ 0 → vf3Q ≠ 0 → vf3P0 ≠ 0 → vg5 ≠ 0 → vxmyz ≠ 0 → vz ≠ 0 → vqF4 ≠ 0 → vqXmZ ≠ 0 →
        ((vf3Q / vl1 ^ 3 / vf3P0)⁻¹) * ((v7m ^ 1 * vqXmZ / vl1) ^ (2 : ℕ)) *
        ((-(vg5 * vxmyz)) / (v7m ^ 1 * vqF4 * (v7m ^ 1 * vqXmZ) * vz)) =
        (-(vf3P0 * vl1 * vqXmZ * vg5 * vxmyz)) / (vf3Q * vqF4 * vz))
      _ _ _ _ _ _ _ _ _ h7m_ne hl1_ne hf3Q_ne hf3P0_ne hg5_ne hxmyz_ne hz_ne hqF4_ne hqXmZ_ne
  have h0 := congrArg (fun x => mod5To49 (PadicInt.toZModPow 5 x)) h2'
  rw [map_zero, map_zero] at h0; rw [← h0]
  have hm3 : ∀ j : Fin 3, mod5To49 (PadicInt.toZModPow 5 (mB3 j)) =
      henselM49 (t3P4_m4 j) (t3P4_s5 j) (mod5To49 (PadicInt.toZModPow 5 m)) := fun j =>
    mod5To49_hensel_root 3 (t3P4_B3 j) fA3 (m0_3 j) (h0_3 j) (h1_3 j) (t3P4_m4 j) (t3P4_s5 j) (hm4_3 j) (hs5_3 j) m
  have hm2 : ∀ j : Fin 3, mod5To49 (PadicInt.toZModPow 5 (mB2 j)) =
      henselM49 (t2P4_m4 j) (t2P4_s5 j) (mod5To49 (PadicInt.toZModPow 5 m)) := fun j =>
    mod5To49_hensel_root 3 (t2P4_B3 j) (fPwCubicPS .P4 0) (m0_2 j) (h0_2 j) (h1_2 j) (t2P4_m4 j) (t2P4_s5 j) (hm4_2 j) (hs5_2 j) m
  have hcomb_eq : mod5To49 (PadicInt.toZModPow 5 (
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P4 m))) +
      log7 ((ev pU2 : ℚ_[7]) / (ev qU2 : ℚ_[7])) -
      h7LocQ7 (ptDiv0Q7 .P4 m) (WBasisQ7 0) -
      h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P1) -
      h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P2) -
      2 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P3) +
      2 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .V0) +
      h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .V1) +
      2 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .V2) +
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P4 m) ⟨tinyDiv [(t3P4_B3 j, mB3 j, 0)], degDiv_tinyDiv _⟩ +
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P4 m) ⟨tinyDiv [(t2P4_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩)) =
      p4H2_49 (mod5To49 (PadicInt.toZModPow 5 m)) := by
    dsimp only [ev]
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, Fin.sum_univ_three,
      toZModPow5_trueGlobalQ2_disk, mod5To49_globalQ2Disk5,
      mod5To49_log7_unit_div_N2 hpU2_u hqU2_u hpU2_M2 hqU2_M2,
      toZModPow5_h7LocQ7_ptDiv0_WBasis, mod5To49_h7TinyW5,
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P4 .P1 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P4 .P2 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P4 .P3 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P4 .V0 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P4 .V1 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P4 .V2 (by decide) (by decide),
      mod5To49_h7TinyBaseAlt5]
    rw [mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P4 (t3P4_B3 0) (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P4 (t3P4_B3 1) (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P4 (t3P4_B3 2) (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P4 (t2P4_B3 0) (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P4 (t2P4_B3 1) (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P4 (t2P4_B3 2) (by decide) (by decide),
      hm3 0, hm3 1, hm3 2, hm2 0, hm2 1, hm2 2]
    rw [show t3P4_B3 0 = .V0 from rfl, show t3P4_B3 1 = .V1 from rfl, show t3P4_B3 2 = .V2 from rfl,
      show t2P4_B3 0 = .V0 from rfl, show t2P4_B3 1 = .V2 from rfl, show t2P4_B3 2 = .P5 from rfl]
    unfold p4H2_49 p4Base49 p4Tiny49 p4W49; ring
  rw [← hcomb_eq]; congr 2
  dsimp only [ev, p, f3QPS, f3P0PS, mB2, mB3] at hlog_comb ⊢
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    rlineWDiv_one, add_zero, Fin.sum_univ_three, Int.cast_one, one_mul, Int.cast_ofNat]
  rw [show baseAltQ7 (t3P4_B3 0) = baseAltQ7 .V0 from rfl, show baseAltQ7 (t3P4_B3 1) = baseAltQ7 .V1 from rfl,
    show baseAltQ7 (t3P4_B3 2) = baseAltQ7 .V2 from rfl, show baseAltQ7 (t2P4_B3 0) = baseAltQ7 .V0 from rfl,
    show baseAltQ7 (t2P4_B3 1) = baseAltQ7 .V2 from rfl, show baseAltQ7 (t2P4_B3 2) = baseAltQ7 .P5 from rfl]
  linear_combination -hlog_comb

-- Separate c0 = 0 lemma for P4 (g = 3 * g1)!
private lemma p4_c0_zero
    (m0_2 : Fin 3 → ℤ_[7]) (m0_s1 m0_s2 : ℤ_[7]) (hm0_s1 : m0_s1 = 0) (hm0_s2 : m0_s2 = 0)
    (T2_0 : Stage2.Div ℚ_[7])
    (hT2_0 : IsChowWDiv 3 T2_0 (t2DenW (diskParam .P4 0).1 (diskParam .P4 0).2.1 (diskParam .P4 0).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P4 0).1 (diskParam .P4 0).2.1 (diskParam .P4 0).2.2))
    (hT2_0_split : T2_0 = ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t2P4_B3 j) (m0_2 j))) 1)
    (qF4 qXmZ : PowerSeries ℤ_[7])
    (hqF4_c0 : ((PowerSeries.constantCoeff qF4 : ℤ_[7]) : ℚ_[7]) = (p4_f4_Q2.coeff ⟨1, by omega⟩ : ℚ_[7]))
    (hqXmZ_c0 : ((PowerSeries.constantCoeff qXmZ : ℤ_[7]) : ℚ_[7]) = (p4_xmz_Q2.coeff ⟨1, by omega⟩ : ℚ_[7])) :
    let lsecPS := PowerSeries.C (diskSpec .P1).y0 * (diskSpec .P4).zPS - PowerSeries.C (diskSpec .P1).z0 * (diskSpec .P4).yPS
    let ltanPS := PowerSeries.C (diskSpec .P1).x0 * qfDx (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS +
      PowerSeries.C (diskSpec .P1).y0 * qfDy (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS +
      PowerSeries.C (diskSpec .P1).z0 * qfDz (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
    let l0PS := lineL0 (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
    let l1PS := (diskSpec .P4).xPS + (diskSpec .P4).yPS + (diskSpec .P4).zPS
    let pU1 := lsecPS ^ 2 * qF4 ^ 3 * l0PS ^ 13
    let qU1 := (diskSpec .P4).zPS ^ 9 * ltanPS ^ 2 * qXmZ ^ 3 * l1PS ^ 9
    (3 : ℤ_[7]) * (
      -trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P4 0))) +
      log7 ((evalPS 0 (dvd_zero 7) pU1 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU1 : ℚ_[7])) +
      4 * h7LocQ7 (baseDiv0Q7 .P4) baseOffsetQ7 +
      2 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .P1) +
      5 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .P3) +
      2 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .P5) -
      3 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .V0) -
      3 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .V2) -
      3 * ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P4) ⟨tinyDiv [(t2P4_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ +
      2 * (h7LocQ7 (baseDiv0Q7 .P4) ⟨tinyDiv [(.P3, m0_s1, 0)], degDiv_tinyDiv _⟩ +
           h7LocQ7 (baseDiv0Q7 .P4) ⟨tinyDiv [(.P5, m0_s2, 0)], degDiv_tinyDiv _⟩)) = 0 := by
  intro lsecPS ltanPS l0PS l1PS pU1 qU1
  have hts1 : (⟨tinyDiv [(.P3, m0_s1, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 :=
    Subtype.ext (by subst hm0_s1; change tinyDiv _ = 0; simp [tinyDiv])
  have hts2 : (⟨tinyDiv [(.P5, m0_s2, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 :=
    Subtype.ext (by subst hm0_s2; change tinyDiv _ = 0; simp [tinyDiv])
  rw [hts1, hts2, h7LocQ7_zero_right, add_zero, mul_zero, add_zero]
  have hA_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P4_F) ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨(2, 1, 0), by decide⟩; simp [Stage2.mapV, zrA_P4_F, mkV3] at h
  have hL1_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (1 : ℚ) 1 1) ≠ 0 := by
    convert L1_V1_Q7_ne; unfold L1_V1_b; rw [mapV_linFormV1]; simp
  have hL0_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (0 : ℚ) 1 3) ≠ 0 := by
    convert goldLine_ne_zero (F := ℚ_[7]) 0; rw [goldLine_eq 0, mapV_linFormV1]; simp
  have hZ_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 0 0 1
    rw [h0, Stage2.evalV_zero, show Stage2.evalV 1 certLineZ_V1 0 0 1 = 1 by decide +kernel, map_one] at h; exact one_ne_zero h
  have hY2_ne : Stage2.mapV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 0 1 0
    rw [h0, Stage2.evalV_zero, show Stage2.evalV 2 certConicY2mXZ_V2 0 1 0 = 1 by decide +kernel, map_one] at h; exact one_ne_zero h
  have hXmZ_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 1 0 0
    rw [h0, Stage2.evalV_zero, show Stage2.evalV 1 certLineXmZ_V1 1 0 0 = 1 by decide +kernel, map_one] at h; exact one_ne_zero h
  have hXmYmZ_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 1 0 0
    rw [h0, Stage2.evalV_zero, show Stage2.evalV 1 certLineXmYmZ_V1 1 0 0 = 1 by decide +kernel, map_one] at h; exact one_ne_zero h
  have hAZ_eq : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P4_F) =
      Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P4_F) := by funext e; simp [Stage2.mapV]
  have hdivA := zrA_P4_divHom T2_0 hT2_0 (hAZ_eq.symm ▸ hA_ne)
  let u :=
    (Stage2.toFuncFieldUnit 3 _ hA_ne) ^ (-9 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hL1_ne) ^ (27 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hL0_ne) ^ (-39 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hZ_ne) ^ (9 : ℤ) *
    (Stage2.toFuncFieldUnit 2 _ hY2_ne) ^ (7 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hXmZ_ne) ^ (8 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hXmYmZ_ne) ^ (8 : ℤ)
  have hdiv_u : Stage2.divFunc u =
      ((11 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P2) + (baseAltQ7 .P3 - baseAltQ7 .P6)) +
      (12 : ℤ) • baseOffsetQ7 + (6 : ℤ) • baseAltQ7 .P1 + (15 : ℤ) • baseAltQ7 .P3 +
      (6 : ℤ) • baseAltQ7 .P5 - (9 : ℤ) • baseAltQ7 .V0 - (9 : ℤ) • baseAltQ7 .V2 -
      (9 : ℤ) • ∑ j : Fin 3, ⟨tinyDiv [(t2P4_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
    apply Subtype.ext; change Stage2.divFuncRaw u = _
    simp only [u, Stage2.divFuncRaw_mul, divFuncRaw_zpow, divFuncRaw_toFuncFieldUnit_eq]
    have hdivA' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P4_F)) hA_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P4_F)) (hAZ_eq.symm ▸ hA_ne) := by congr 1
    have hdivL1' : Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (1 : ℚ) 1 1)) hL1_ne = D0_altQ7 + RLineF ℚ_[7] 0 := by
      have h1 : Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (1 : ℚ) 1 1)) hL1_ne = Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne := by congr 1
      rw [h1]; unfold D0_altQ7; abel
    have hdivL0' : Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (0 : ℚ) 1 3)) hL0_ne =
        RLineF ℚ_[7] 0 + Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 := by
      have h1 : Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (0 : ℚ) 1 3)) hL0_ne =
          Stage2.divHom 1 (goldLine 0) (goldLine_ne_zero 0) := by
        congr 1; rw [goldLine_eq 0, mapV_linFormV1]; simp
      rw [h1, RLineF, show goldBasePt ℚ_[7] 0 = diskParamPt .P0 0 from diskParamPt_P0_zero.symm]; abel
    rw [hdivA', hdivA, hT2_0_split, hdivL1', hdivL0',
      divHom_Z_Q7_occ hZ_ne, divHom_Y2mXZ_Q7_occ hY2_ne, divHom_XmZ_Q7_occ hXmZ_ne, divHom_XmYmZ_Q7_occ hXmYmZ_ne]
    ext pl
    simp only [Fin.sum_univ_three, AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul,
      baseAltQ7, baseOffsetQ7, tinyDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      t2P4_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      smul_eq_mul, add_zero]
    ring
  have hlead := (p4_uConst_lead hA_ne hL1_ne hL0_ne hZ_ne hY2_ne hXmZ_ne hXmYmZ_ne).2
  have hloc_u : h7LocQ7 (baseDiv0Q7 .P4) (Stage2.divFunc u) =
      -3 * trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P4 0))) +
      12 * h7LocQ7 (baseDiv0Q7 .P4) baseOffsetQ7 +
      6 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .P1) +
      15 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .P3) +
      6 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .P5) -
      9 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .V0) -
      9 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .V2) -
      9 * ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P4) ⟨tinyDiv [(t2P4_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
    have hdB : ∀ (B : Disk11), B ≠ .P4 → B ≠ .P0 → Disjoint (baseDiv0Q7 .P4).1.support (baseAltQ7 B).1.support :=
      fun B h4 h0 => disjoint_ptDiv0Q7_baseAltQ7 .P4 B h4.symm h0 0
    have hdT : ∀ (B : Disk11) (x : ℤ_[7]), B ≠ .P4 → B ≠ .P0 → Disjoint (baseDiv0Q7 .P4).1.support (tinyDiv [(B, x, 0)]).support :=
      fun B x h4 h0 => disjoint_ptDiv0Q7_tinyDiv1 .P4 B h4 h0 0 x
    have hdO : Disjoint (baseDiv0Q7 .P4).1.support baseOffsetQ7.1.support := disjoint_ptDiv0Q7_baseOffsetQ7 .P4 0
    have hd_EP4 : Disjoint (baseDiv0Q7 .P4).1.support
        ((11 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P2) + (baseAltQ7 .P3 - baseAltQ7 .P6)).1.support :=
      disjoint_support_add
        (Disjoint.mono_right (support_zsmul_subset (11 : ℤ) _) (disjoint_support_sub (hdB .P1 (by decide) (by decide)) (hdB .P2 (by decide) (by decide))))
        (disjoint_support_sub (hdB .P3 (by decide) (by decide)) (hdB .P6 (by decide) (by decide)))
    have hd_t2 : Disjoint (baseDiv0Q7 .P4).1.support (∑ j : Fin 3, (⟨tinyDiv [(t2P4_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7])).1.support := by
      rw [Fin.sum_univ_three]
      exact disjoint_support_add (disjoint_support_add (hdT (t2P4_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P4_B3 1) (m0_2 1) (by decide) (by decide))) (hdT (t2P4_B3 2) (m0_2 2) (by decide) (by decide))
    rw [hdiv_u]
    have h1 := disjoint_support_add hd_EP4 (Disjoint.mono_right (support_zsmul_subset (12 : ℤ) _) hdO)
    have h2 := disjoint_support_add h1 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdB .P1 (by decide) (by decide)))
    have h3 := disjoint_support_add h2 (Disjoint.mono_right (support_zsmul_subset (15 : ℤ) _) (hdB .P3 (by decide) (by decide)))
    have h4 := disjoint_support_add h3 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdB .P5 (by decide) (by decide)))
    have h5 := disjoint_support_sub h4 (Disjoint.mono_right (support_zsmul_subset (9 : ℤ) _) (hdB .V0 (by decide) (by decide)))
    have h6 := disjoint_support_sub h5 (Disjoint.mono_right (support_zsmul_subset (9 : ℤ) _) (hdB .V2 (by decide) (by decide)))
    rw [h7LocQ7_sub_right h6 (Disjoint.mono_right (support_zsmul_subset (9 : ℤ) _) hd_t2),
      h7LocQ7_sub_right h5 (Disjoint.mono_right (support_zsmul_subset (9 : ℤ) _) (hdB .V2 (by decide) (by decide))),
      h7LocQ7_sub_right h4 (Disjoint.mono_right (support_zsmul_subset (9 : ℤ) _) (hdB .V0 (by decide) (by decide))),
      h7LocQ7_add_right h3 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdB .P5 (by decide) (by decide))),
      h7LocQ7_add_right h2 (Disjoint.mono_right (support_zsmul_subset (15 : ℤ) _) (hdB .P3 (by decide) (by decide))),
      h7LocQ7_add_right h1 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdB .P1 (by decide) (by decide))),
      h7LocQ7_add_right hd_EP4 (Disjoint.mono_right (support_zsmul_subset (12 : ℤ) _) hdO),
      h7LocQ7_zsmul_right 9 hd_t2, h7LocQ7_zsmul_right 9 (hdB .V2 (by decide) (by decide)),
      h7LocQ7_zsmul_right 9 (hdB .V0 (by decide) (by decide)), h7LocQ7_zsmul_right 6 (hdB .P5 (by decide) (by decide)),
      h7LocQ7_zsmul_right 15 (hdB .P3 (by decide) (by decide)), h7LocQ7_zsmul_right 6 (hdB .P1 (by decide) (by decide)),
      h7LocQ7_zsmul_right 12 hdO]
    have hG1 := trueGlobalQ1_P4_eq
    have hEP4_eq : (11 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P2) + (baseAltQ7 .P3 - baseAltQ7 .P6) =
        (11 : ℤ) • (baseDiv0Q7 .P1 - baseDiv0Q7 .P2) + (baseDiv0Q7 .P3 - baseDiv0Q7 .P6) := by
      apply Subtype.ext; ext v
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, baseAltQ7, baseDiv0Q7,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    have hsum2 : h7LocQ7 (baseDiv0Q7 .P4) (∑ j : Fin 3, ⟨tinyDiv [(t2P4_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) =
        ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P4) ⟨tinyDiv [(t2P4_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three,
        h7LocQ7_add_right (disjoint_support_add (hdT (t2P4_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P4_B3 1) (m0_2 1) (by decide) (by decide))) (hdT (t2P4_B3 2) (m0_2 2) (by decide) (by decide)),
        h7LocQ7_add_right (hdT (t2P4_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P4_B3 1) (m0_2 1) (by decide) (by decide))]
    rw [hEP4_eq, hsum2]; push_cast; linear_combination hG1
  have hpq0 : ((evalPS 0 (dvd_zero 7) pU1 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU1 : ℚ_[7])) = (134217728 : ℚ_[7]) / 19683 := by
    have hev0 : ∀ p : PowerSeries ℤ_[7], evalPS 0 (dvd_zero 7) p = PowerSeries.constantCoeff p := fun p => evalPSFun_zero_arg p
    rw [hev0 pU1, hev0 qU1]
    have hP4c0 : algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P4).xPS) = 1 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P4).yPS) = 1 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P4).zPS) = 1 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P4).coeff0_coords.1]; simp [diskSpec]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P4).coeff0_coords.2.1]; simp [diskSpec]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P4).coeff0_coords.2.2]; simp [diskSpec]
    have hlsec_0 : ((PowerSeries.constantCoeff lsecPS : ℤ_[7]) : ℚ_[7]) = 1 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff lsecPS) = 1
      simp only [lsecPS, map_sub, map_mul, PowerSeries.constantCoeff_C, hP4c0.2.1, hP4c0.2.2]; simp [diskSpec]
    have hltan_0 : ((PowerSeries.constantCoeff ltanPS : ℤ_[7]) : ℚ_[7]) = 2 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff ltanPS) = 2
      simp only [ltanPS, qfDx, qfDy, qfDz, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
        PowerSeries.constantCoeff_C, hP4c0.1, hP4c0.2.1, hP4c0.2.2]; simp [diskSpec]
    have hl0_0 : ((PowerSeries.constantCoeff l0PS : ℤ_[7]) : ℚ_[7]) = 4 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff l0PS) = 4
      simp only [l0PS, lineL0, map_add, map_mul, map_ofNat, hP4c0.2.1, hP4c0.2.2]; norm_num
    have hl1_0 : ((PowerSeries.constantCoeff l1PS : ℤ_[7]) : ℚ_[7]) = 3 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff l1PS) = 3
      simp only [l1PS, map_add, hP4c0.1, hP4c0.2.1, hP4c0.2.2]; norm_num
    have hz_0 : ((PowerSeries.constantCoeff (diskSpec .P4).zPS : ℤ_[7]) : ℚ_[7]) = 1 := hP4c0.2.2
    simp only [pU1, qU1, map_mul, map_pow, PadicInt.coe_mul, PadicInt.coe_pow,
      hlsec_0, hqF4_c0, hl0_0, hz_0, hltan_0, hqXmZ_c0, hl1_0]
    norm_num [p4_f4_Q2, p4_xmz_Q2]
  have hlog_sum : log7 ((7625597484987 : ℚ_[7]) / 2417851639229258349412352) +
      3 * log7 ((134217728 : ℚ_[7]) / 19683) = 0 := by
    have h3 : (3 : ℤ_[7]) * log7 ((134217728 : ℚ_[7]) / 19683) = log7 (((134217728 : ℚ_[7]) / 19683) ^ (3 : ℕ)) := by
      simpa using (log7_pow (by norm_num : ((134217728 : ℚ_[7]) / 19683) ≠ 0) 3).symm
    rw [h3, ← log7_mul (by norm_num) (by norm_num),
      show ((7625597484987 : ℚ_[7]) / 2417851639229258349412352) * ((134217728 : ℚ_[7]) / 19683) ^ (3 : ℕ) = 1 by norm_num, log7_one]
  rw [hpq0]; linear_combination hloc_u.symm + hlead + hlog_sum

private lemma p4_H1_zero (m : ℤ_[7]) (hm : m ≠ 0) (T2_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2))
    (hHess : qcHessPrim (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2 ≠ 0)
    (hDx : qfDx (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2 ≠ 0)
    (h1 : qcH1 .P4 m T2_div hT2.deg = 0)
    (m0_2 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (fPwCubicPS .P4 0)) (t2P4_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (fPwCubicPS .P4 0)) (t2P4_B3 j)))) ≠ 0)
    (hT2_split : T2_div = ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t2P4_B3 j)
      (m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 (fPwCubicPS .P4 0) (t2P4_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))))) 1)
    (m0_s1 m0_s2 : ℤ_[7])
    (h0_s1 : evalPS (7 * m0_s1) (dvd_mul_right 7 m0_s1) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS)) .P3) = 0)
    (h1_s1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_s1 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS)) .P3))) ≠ 0)
    (h0_s2 : evalPS (7 * m0_s2) (dvd_mul_right 7 m0_s2) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS)) .P5) = 0)
    (h1_s2 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_s2 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS)) .P5))) ≠ 0)
    (hsec_m :
      let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
      let m1 := m0_s1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P3 m0_s1 h0_s1 h1_s1)
      let m2 := m0_s2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P5 m0_s2 h0_s2 h1_s2)
      let p := diskParam .P4 m
      let lsecP0m := (diskSpec .P1).y0 * p.2.2 - (diskSpec .P1).z0 * p.2.1
      let ltanAm := (diskSpec .P1).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P1).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P1).z0 * qfDz p.1 p.2.1 p.2.2
      PadicInt.toZMod lsecP0m ≠ 0 ∧ PadicInt.toZMod ltanAm ≠ 0 ∧
      Disjoint (ptDiv0Q7 .P4 m).1.support (subD0Q7 2 (tanResDivQ7 .P4 m) (degDiv_tanResDivQ7 .P4 m)).1.support ∧
      h7LocQ7 (ptDiv0Q7 .P4 m) (subD0Q7 2 (tanResDivQ7 .P4 m) (degDiv_tanResDivQ7 .P4 m)) =
        log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) / (ltanAm : ℚ_[7]) ^ 2) /
              (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (lsecP0m : ℚ_[7]) ^ 2)) +
        2 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P1) +
        2 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P3) + 2 * h7LocQ7 (ptDiv0Q7 .P4 m) ⟨tinyDiv [(.P3, m1, 0)], degDiv_tinyDiv _⟩ +
        2 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P5) + 2 * h7LocQ7 (ptDiv0Q7 .P4 m) ⟨tinyDiv [(.P5, m2, 0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 (ptDiv0Q7 .P4 m) baseOffsetQ7)
    (qF4 qXmZ : PowerSeries ℤ_[7])
    (hqF4_u : PadicInt.toZMod (PowerSeries.constantCoeff qF4) ≠ 0)
    (hqXmZ_u : PadicInt.toZMod (PowerSeries.constantCoeff qXmZ) ≠ 0)
    (hf4_ev : evalPS (7 * m) (dvd_mul_right 7 m) (qcF4Prim (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) qF4)
    (hxmz_ev : evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec .P4).xPS - (diskSpec .P4).zPS) = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) qXmZ) :
    let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
    let lsecPS := PowerSeries.C (diskSpec .P1).y0 * (diskSpec .P4).zPS - PowerSeries.C (diskSpec .P1).z0 * (diskSpec .P4).yPS
    let ltanPS := PowerSeries.C (diskSpec .P1).x0 * qfDx (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS +
      PowerSeries.C (diskSpec .P1).y0 * qfDy (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS +
      PowerSeries.C (diskSpec .P1).z0 * qfDz (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
    let l0PS := lineL0 (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
    let l1PS := (diskSpec .P4).xPS + (diskSpec .P4).yPS + (diskSpec .P4).zPS
    let pU1 := lsecPS ^ 2 * qF4 ^ 3 * l0PS ^ 13
    let qU1 := (diskSpec .P4).zPS ^ 9 * ltanPS ^ 2 * qXmZ ^ 3 * l1PS ^ 9
    let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 (fPwCubicPS .P4 0) (t2P4_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mS1 := m0_s1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P3 m0_s1 h0_s1 h1_s1)
    let mS2 := m0_s2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P5 m0_s2 h0_s2 h1_s2);
    (-trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P4 m)))) +
    log7 ((evalPS (7 * m) (dvd_mul_right 7 m) pU1 : ℚ_[7]) / (evalPS (7 * m) (dvd_mul_right 7 m) qU1 : ℚ_[7])) +
    4 * h7LocQ7 (ptDiv0Q7 .P4 m) baseOffsetQ7 +
    2 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P1) +
    5 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P3) +
    2 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P5) -
    3 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .V0) -
    3 * h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .V2) -
    3 * (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P4 m) ⟨tinyDiv [(t2P4_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩) +
    2 * (h7LocQ7 (ptDiv0Q7 .P4 m) ⟨tinyDiv [(.P3, mS1, 0)], degDiv_tinyDiv _⟩ +
         h7LocQ7 (ptDiv0Q7 .P4 m) ⟨tinyDiv [(.P5, mS2, 0)], degDiv_tinyDiv _⟩) = 0 := by
  intro LsecPS lsecPS ltanPS l0PS l1PS pU1 qU1 mB2 mS1 mS2
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let p := diskParam .P4 m
  rcases hsec_m with ⟨hlsec_u, hltan_u, hd_tan, hv_tan⟩
  rcases p4_subD0_T2_eq m T2_div hT2.deg mB2 hT2_split with ⟨hd_T2, hv_T2⟩
  rcases h7LocQ7_ptDiv0_baseAlt_P4_move m hm with ⟨hd_P4, hv_P4⟩
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .P4 .P1 (by decide) (by decide) m
  have hd_3T2 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_T2
  have hd_3P1 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P1
  have hd_3P4 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P4
  have hd_a := disjoint_support_sub hd_3T2 hd_tan
  have hd_b := disjoint_support_add hd_a hd_3P1
  have h1' := h1; unfold qcH1 at h1'
  rw [Eclean1Q7_eq, h7LocQ7_add_right hd_b hd_3P4, h7LocQ7_add_right hd_a hd_3P1,
    h7LocQ7_sub_right hd_3T2 hd_tan, h7LocQ7_zsmul_right 3 hd_T2,
    h7LocQ7_zsmul_right 3 hd_P1, h7LocQ7_zsmul_right 3 hd_P4, hv_T2, hv_tan, hv_P4] at h1'
  have hlog_comb :
      log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) /
        (((diskSpec .P1).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P1).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P1).z0 * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2) /
        (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (((diskSpec .P1).y0 * p.2.2 - (diskSpec .P1).z0 * p.2.1 : ℤ_[7]) : ℚ_[7]) ^ 2)) -
      3 * log7 (((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7])) +
      log7 (qcPsi1Q7 .P4 m) =
      log7 ((ev pU1 : ℚ_[7]) / (ev qU1 : ℚ_[7])) := by
    have h7m_ne : ((7 * m : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
    have hl1_ne : ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P4 m
    have hne_u : ∀ (q : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0 →
        (ev q : ℚ_[7]) ≠ 0 := fun q hq h0 =>
      hq (by rw [← toZMod_evalPS (dvd_mul_right 7 m) q, PadicInt.coe_eq_zero.mp h0, map_zero])
    rcases toModSer5_coords .P4 with ⟨hx5, hy5, hz5⟩
    have hl0_u : PadicInt.toZMod (PowerSeries.constantCoeff l0PS) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
      have h5 : toModSer5 l0PS = p4_l0_5 := by simp only [l0PS, lineL0, map_add, map_mul, map_ofNat, hy5, hz5]; decide +kernel
      change mod5To7 (toModSer5 l0PS).c0 ≠ 0; rw [h5]; decide
    have hz_u : PadicInt.toZMod (PowerSeries.constantCoeff (diskSpec .P4).zPS) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
      change mod5To7 (toModSer5 (diskSpec .P4).zPS).c0 ≠ 0; rw [hz5]; decide
    have hl0_ne := hne_u l0PS hl0_u; have hz_ne := hne_u (diskSpec .P4).zPS hz_u
    have hqF4_ne := hne_u qF4 hqF4_u; have hqXmZ_ne := hne_u qXmZ hqXmZ_u
    have hHess_ne : ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr hHess
    have hDx_ne : ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr hDx
    have hev_lsec : (diskSpec .P1).y0 * p.2.2 - (diskSpec .P1).z0 * p.2.1 = ev lsecPS := by simp only [ev, p, lsecPS, map_sub, map_mul, evalPS_C]; rfl
    have hev_ltan : (diskSpec .P1).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P1).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P1).z0 * qfDz p.1 p.2.1 p.2.2 = ev ltanPS := by
      simp only [ev, p, ltanPS, qfDx, qfDy, qfDz, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, evalPS_C]; rfl
    have hlsec_ne : (ev lsecPS : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (fun h0 => hlsec_u (by rw [hev_lsec, h0, map_zero]))
    have hltan_ne : (ev ltanPS : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (fun h0 => hltan_u (by rw [hev_ltan, h0, map_zero]))
    have hev_xmz : p.1 - p.2.2 = ev ((diskSpec .P4).xPS - (diskSpec .P4).zPS) := by simp only [ev, p, map_sub]; rfl
    have hev_f4 : qcF4Prim p.1 p.2.1 p.2.2 = ev (qcF4Prim (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) := by
      simp only [ev, p, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    have hev_l0 : lineL0 p.1 p.2.1 p.2.2 = ev l0PS := by simp only [ev, p, l0PS, lineL0, map_add, map_mul, map_ofNat]; rfl
    have hL1_ev : ev l1PS = p.1 + p.2.1 + p.2.2 := by simp only [ev, p, l1PS, map_add]; rfl
    have hL1_coe : ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) = (p.1 : ℚ_[7]) + p.2.1 + p.2.2 := by simp
    have hPsi1N : ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (qcF4Prim (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) : ℚ_[7]) ^ 3 *
        ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * (ev l0PS : ℚ_[7]) ^ 13 := by
      unfold qcPsi1Num; rw [hev_f4, hev_l0]; simp only [PadicInt.coe_mul, PadicInt.coe_pow]
    have hPsi1D : ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (diskSpec .P4).zPS : ℚ_[7]) ^ 9 * ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) *
        ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 13 := by
      unfold qcPsi1Den lineL1; simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_add]; rfl
    have hB_ne : ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) / (ev ltanPS : ℚ_[7]) ^ 2) /
        (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (ev lsecPS : ℚ_[7]) ^ 2)) ≠ 0 :=
      div_ne_zero (div_ne_zero (mul_ne_zero hHess_ne (hL1_coe.symm ▸ hl1_ne)) (pow_ne_zero 2 hltan_ne)) (div_ne_zero hDx_ne (pow_ne_zero 2 hlsec_ne))
    have hC_ne : ((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := by
      rw [hev_xmz, show ev ((diskSpec .P4).xPS - (diskSpec .P4).zPS) = (7 * m) ^ 1 * ev qXmZ from hxmz_ev, PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqXmZ_ne) (hL1_coe.symm ▸ hl1_ne)
    have hD_ne : qcPsi1Q7 .P4 m ≠ 0 := by
      unfold qcPsi1Q7; dsimp only; change ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0
      rw [hPsi1N, hPsi1D, show ev (qcF4Prim _ _ _) = (7 * m) ^ 1 * ev qF4 from hf4_ev]
      simp only [PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqF4_ne)) hDx_ne) (pow_ne_zero 13 hl0_ne))
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 9 hz_ne) hHess_ne) (pow_ne_zero 13 hl1_ne))
    rw [hev_lsec, hev_ltan]
    have hpow3 : ∀ (x : ℚ_[7]), x ≠ 0 → -3 * log7 x = log7 (x ^ (-3 : ℤ)) := fun x hx => by rw [log7_zpow hx (-3)]; norm_num
    rw [sub_eq_add_neg, show -(3 * log7 _) = -3 * log7 _ by ring, hpow3 _ hC_ne,
      ← log7_mul hB_ne (zpow_ne_zero (-3) hC_ne), ← log7_mul (mul_ne_zero hB_ne (zpow_ne_zero (-3) hC_ne)) hD_ne]
    congr 1; unfold qcPsi1Q7; dsimp only
    change _ * _ * (((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) = _
    rw [hPsi1N, hPsi1D, hev_xmz, show ev (qcF4Prim _ _ _) = (7 * m) ^ 1 * ev qF4 from hf4_ev,
      show ev ((diskSpec .P4).xPS - (diskSpec .P4).zPS) = (7 * m) ^ 1 * ev qXmZ from hxmz_ev, hL1_coe]
    simp only [pU1, qU1, map_mul, map_pow, hL1_ev, hL1_coe, PadicInt.coe_mul, PadicInt.coe_pow]
    exact (by
      intro v7m vl1 vl0 vlsec vltan vqF4 vz vqXmZ vHess vDx
        (h1 : v7m ≠ 0) (h2 : vl1 ≠ 0) (h3 : vl0 ≠ 0) (h4 : vlsec ≠ 0) (h5 : vltan ≠ 0)
        (h6 : vqF4 ≠ 0) (h7 : vz ≠ 0) (h8 : vqXmZ ≠ 0) (h9 : vHess ≠ 0) (h10 : vDx ≠ 0)
      simp only [zpow_neg, zpow_ofNat]; field_simp :
      ∀ (v7m vl1 vl0 vlsec vltan vqF4 vz vqXmZ vHess vDx : ℚ_[7]),
        v7m ≠ 0 → vl1 ≠ 0 → vl0 ≠ 0 → vlsec ≠ 0 → vltan ≠ 0 → vqF4 ≠ 0 → vz ≠ 0 → vqXmZ ≠ 0 → vHess ≠ 0 → vDx ≠ 0 →
        ((vHess * vl1 / vltan ^ 2) / (vDx / vlsec ^ 2)) *
        ((v7m ^ 1 * vqXmZ / vl1) ^ (-3 : ℤ)) *
        (((v7m ^ 1 * vqF4) ^ 3 * vDx * vl0 ^ 13) / (vz ^ 9 * vHess * vl1 ^ 13)) =
        (vlsec ^ 2 * vqF4 ^ 3 * vl0 ^ 13) / (vz ^ 9 * vltan ^ 2 * vqXmZ ^ 3 * vl1 ^ 9))
      _ _ _ _ _ _ _ _ _ _ h7m_ne hl1_ne hl0_ne hlsec_ne hltan_ne hqF4_ne hz_ne hqXmZ_ne hHess_ne hDx_ne
  dsimp only [ev, p, mB2, mS1, mS2] at hlog_comb h1' ⊢
  simp only [Fin.sum_univ_three] at h1' ⊢
  rw [show baseAltQ7 (t2P4_B3 0) = baseAltQ7 .V0 from rfl, show baseAltQ7 (t2P4_B3 1) = baseAltQ7 .V2 from rfl,
    show baseAltQ7 (t2P4_B3 2) = baseAltQ7 .P5 from rfl] at h1'
  linear_combination h1' - hlog_comb

private lemma p4_g1_mod49
    (m0_2 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (fPwCubicPS .P4 0)) (t2P4_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (fPwCubicPS .P4 0)) (t2P4_B3 j)))) ≠ 0)
    (hm4_2 : ∀ j, PadicInt.toZModPow 4 (m0_2 j) = (t2P4_m4 j : ZMod (7 ^ 4)))
    (hs5_2 : ∀ j, toModSer5 (henselRootPSFrom 3 (fPwCubicPS .P4 0) (t2P4_B3 j) (m0_2 j) (h0_2 j) (h1_2 j)) = t2P4_s5 j)
    (m0_s1 m0_s2 : ℤ_[7])
    (h0_s1 : evalPS (7 * m0_s1) (dvd_mul_right 7 m0_s1) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS)) .P3) = 0)
    (h1_s1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_s1 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS)) .P3))) ≠ 0)
    (h0_s2 : evalPS (7 * m0_s2) (dvd_mul_right 7 m0_s2) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS)) .P5) = 0)
    (h1_s2 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_s2 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS)) .P5))) ≠ 0)
    (hm4_s1 : PadicInt.toZModPow 4 m0_s1 = (0 : ZMod (7 ^ 4)))
    (hm4_s2 : PadicInt.toZModPow 4 m0_s2 = (0 : ZMod (7 ^ 4)))
    (hs5_s1 : toModSer5 (henselRootPSFrom 1 (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) .P3 m0_s1 h0_s1 h1_s1) = secP4_s5_1)
    (hs5_s2 : toModSer5 (henselRootPSFrom 1 (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) .P5 m0_s2 h0_s2 h1_s2) = secP4_s5_2)
    (pU1 qU1 : PowerSeries ℤ_[7])
    (hpU1_u : PadicInt.toZMod (PowerSeries.constantCoeff pU1) ≠ 0)
    (hqU1_u : PadicInt.toZMod (PowerSeries.constantCoeff qU1) ≠ 0)
    (hpU1_M2 : toModSerN 2 pU1 = p4_pU1_2) (hqU1_M2 : toModSerN 2 qU1 = p4_qU1_2) (mm : ℤ_[7]) :
    let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
    let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 (fPwCubicPS .P4 0) (t2P4_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mS1 := m0_s1 + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 1 LsecPS .P3 m0_s1 h0_s1 h1_s1)
    let mS2 := m0_s2 + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 1 LsecPS .P5 m0_s2 h0_s2 h1_s2)
    mod5To49 (PadicInt.toZModPow 5 ((3 : ℤ_[7]) * (
      -trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P4 mm))) +
      log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU1 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU1 : ℚ_[7])) +
      4 * h7LocQ7 (ptDiv0Q7 .P4 mm) baseOffsetQ7 +
      2 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .P1) +
      5 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .P3) +
      2 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .P5) -
      3 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .V0) -
      3 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .V2) -
      3 * ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(t2P4_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩ +
      2 * (h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(.P3, mS1, 0)], degDiv_tinyDiv _⟩ +
           h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(.P5, mS2, 0)], degDiv_tinyDiv _⟩)))) =
    3 * p4H1_49 (mod5To49 (PadicInt.toZModPow 5 mm)) := by
  intro LsecPS mB2 mS1 mS2
  have hm2 : ∀ j : Fin 3, mod5To49 (PadicInt.toZModPow 5 (mB2 j)) =
      henselM49 (t2P4_m4 j) (t2P4_s5 j) (mod5To49 (PadicInt.toZModPow 5 mm)) := fun j =>
    mod5To49_hensel_root 3 (t2P4_B3 j) (fPwCubicPS .P4 0) (m0_2 j) (h0_2 j) (h1_2 j) (t2P4_m4 j) (t2P4_s5 j) (hm4_2 j) (hs5_2 j) mm
  have hmS1 : mod5To49 (PadicInt.toZModPow 5 mS1) = henselM49 0 secP4_s5_1 (mod5To49 (PadicInt.toZModPow 5 mm)) :=
    mod5To49_hensel_root 1 .P3 LsecPS m0_s1 h0_s1 h1_s1 0 secP4_s5_1 hm4_s1 hs5_s1 mm
  have hmS2 : mod5To49 (PadicInt.toZModPow 5 mS2) = henselM49 0 secP4_s5_2 (mod5To49 (PadicInt.toZModPow 5 mm)) :=
    mod5To49_hensel_root 1 .P5 LsecPS m0_s2 h0_s2 h1_s2 0 secP4_s5_2 hm4_s2 hs5_s2 mm
  simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, Fin.sum_univ_three,
    toZModPow5_trueGlobalQ1_disk, mod5To49_globalQ1Disk5,
    mod5To49_log7_unit_div_N2 hpU1_u hqU1_u hpU1_M2 hqU1_M2,
    toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To49_h7TinyBaseOffset5,
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P4 .P1 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P4 .P3 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P4 .P5 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P4 .V0 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P4 .V2 (by decide) (by decide),
    mod5To49_h7TinyBaseAlt5]
  rw [mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P4 (t2P4_B3 0) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P4 (t2P4_B3 1) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P4 (t2P4_B3 2) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P4 .P3 (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P4 .P5 (by decide) (by decide),
    hm2 0, hm2 1, hm2 2, hmS1, hmS2]
  rw [show t2P4_B3 0 = .V0 from rfl, show t2P4_B3 1 = .V2 from rfl, show t2P4_B3 2 = .P5 from rfl]
  unfold p4H1_49 p4Base49 p4Tiny49 p4Off49; ring

private lemma p4_S1_series
    (m0_2 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (fPwCubicPS .P4 0)) (t2P4_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (fPwCubicPS .P4 0)) (t2P4_B3 j)))) ≠ 0)
    (m0_s1 m0_s2 : ℤ_[7])
    (h0_s1 : evalPS (7 * m0_s1) (dvd_mul_right 7 m0_s1) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS)) .P3) = 0)
    (h1_s1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_s1 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS)) .P3))) ≠ 0)
    (h0_s2 : evalPS (7 * m0_s2) (dvd_mul_right 7 m0_s2) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS)) .P5) = 0)
    (h1_s2 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_s2 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS)) .P5))) ≠ 0)
    (pU1 qU1 : PowerSeries ℤ_[7])
    (hpU1_u : PadicInt.toZMod (PowerSeries.constantCoeff pU1) ≠ 0)
    (hqU1_u : PadicInt.toZMod (PowerSeries.constantCoeff qU1) ≠ 0) :
    let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
    let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 (fPwCubicPS .P4 0) (t2P4_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mS1 : ℤ_[7] → ℤ_[7] := fun mm => m0_s1 + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 1 LsecPS .P3 m0_s1 h0_s1 h1_s1)
    let mS2 : ℤ_[7] → ℤ_[7] := fun mm => m0_s2 + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 1 LsecPS .P5 m0_s2 h0_s2 h1_s2)
    let g1 : ℤ_[7] → ℤ_[7] := fun mm =>
      -trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P4 mm))) +
      log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU1 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU1 : ℚ_[7])) +
      4 * h7LocQ7 (ptDiv0Q7 .P4 mm) baseOffsetQ7 +
      2 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .P1) +
      5 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .P3) +
      2 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .P5) -
      3 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .V0) -
      3 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .V2) -
      3 * ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(t2P4_B3 j, mB2 mm j, 0)], degDiv_tinyDiv _⟩ +
      2 * (h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(.P3, mS1 mm, 0)], degDiv_tinyDiv _⟩ +
           h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(.P5, mS2 mm, 0)], degDiv_tinyDiv _⟩)
    let C1_0 : ℤ_[7] :=
      -trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P4 0))) +
      log7 ((evalPS 0 (dvd_zero 7) pU1 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU1 : ℚ_[7])) +
      4 * h7LocQ7 (baseDiv0Q7 .P4) baseOffsetQ7 +
      2 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .P1) +
      5 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .P3) +
      2 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .P5) -
      3 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .V0) -
      3 * h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 .V2) -
      3 * ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P4) ⟨tinyDiv [(t2P4_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ +
      2 * (h7LocQ7 (baseDiv0Q7 .P4) ⟨tinyDiv [(.P3, m0_s1, 0)], degDiv_tinyDiv _⟩ +
           h7LocQ7 (baseDiv0Q7 .P4) ⟨tinyDiv [(.P5, m0_s2, 0)], degDiv_tinyDiv _⟩)
    Nonempty { S1 : QcSeries g1 // S1.c 0 = C1_0 } := by
  intro LsecPS mB2 mS1 mS2 g1 C1_0
  let S_t2 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(t2P4_B3 j, mB2 mm j, m0_2 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P4, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(t2P4_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P4 (t2P4_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_2 j)
      (henselRootPSFrom 3 (fPwCubicPS .P4 0) (t2P4_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P4 (t2P4_B3 j) (by fin_cases j <;> decide) (m0_2 j))
  let S_s1 : QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(.P3, mS1 mm, m0_s1)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P4, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(.P3, m0_s1, 0)], degDiv_tinyDiv _⟩) :=
    (qcSeries_ptDiv0_tinyDiv1_shifted .P4 .P3 (by decide) (by decide) m0_s1
      (henselRootPSFrom 1 LsecPS .P3 m0_s1 h0_s1 h1_s1)
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P4 .P3 (by decide) m0_s1)
  let S_s2 : QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(.P5, mS2 mm, m0_s2)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P4, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(.P5, m0_s2, 0)], degDiv_tinyDiv _⟩) :=
    (qcSeries_ptDiv0_tinyDiv1_shifted .P4 .P5 (by decide) (by decide) m0_s2
      (henselRootPSFrom 1 LsecPS .P5 m0_s2 h0_s2 h1_s2)
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P4 .P5 (by decide) m0_s2)
  let S1_var :=
    ((((((((((qcSeries_trueGlobalQ1_sub_base .P4).neg.add
      ((QcSeries.ofLog7UnitDiv pU1 qU1 hpU1_u hqU1_u).sub (QcSeries.const (log7 ((evalPS 0 (dvd_zero 7) pU1 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU1 : ℚ_[7])))))).add
      ((qcSeries_tiny_baseOffset_zero .P4).zsmul 4)).add
      ((qcSeries_tiny_baseAlt_zero .P4 .P1 (by decide)).zsmul 2)).add
      ((qcSeries_tiny_baseAlt_zero .P4 .P3 (by decide)).zsmul 5)).add
      ((qcSeries_tiny_baseAlt_zero .P4 .P5 (by decide)).zsmul 2)).sub
      ((qcSeries_tiny_baseAlt_zero .P4 .V0 (by decide)).zsmul 3)).sub
      ((qcSeries_tiny_baseAlt_zero .P4 .V2 (by decide)).zsmul 3)).sub
      ((QcSeries.fin3Sum _ S_t2).zsmul 3)).add
      ((S_s1.add S_s2).zsmul 2))
  let S1 : QcSeries g1 := ((QcSeries.const C1_0).add S1_var).cast (by
    funext mm; dsimp only [g1, C1_0]
    have hsO := h7LocQ7_ptDiv0_split_base_tiny .P4 mm baseOffsetQ7 (disjoint_ptDiv0Q7_baseOffsetQ7 .P4 0)
      (disjoint_tinyDiv1_baseOffsetQ7 .P4 mm 0)
    have hsB : ∀ (B : Disk11) (hB4 : B ≠ .P4) (hB0 : B ≠ .P0),
        h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 B) = h7LocQ7 (baseDiv0Q7 .P4) (baseAltQ7 B) +
        h7LocQ7 ⟨tinyDiv [(.P4, mm, 0)], degDiv_tinyDiv _⟩ (baseAltQ7 B) := fun B hB4 hB0 =>
      h7LocQ7_ptDiv0_split_base_tiny .P4 mm (baseAltQ7 B) (disjoint_ptDiv0Q7_baseAltQ7 .P4 B hB4.symm hB0 0)
        (disjoint_tinyDiv1_baseAltQ7 .P4 B hB4.symm mm 0)
    have hsT : ∀ (B : Disk11) (hB4 : B ≠ .P4) (hB0 : B ≠ .P0) (mB m0 : ℤ_[7]),
        h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(B, mB, 0)], degDiv_tinyDiv _⟩ =
        h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(B, mB, m0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 (baseDiv0Q7 .P4) ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 ⟨tinyDiv [(.P4, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ := fun B hB4 hB0 mB m0 =>
      h7LocQ7_ptDiv0_tiny_split_m0 .P4 B hB4 hB0 mm mB m0
    simp only [hsO,
      hsB .P1 (by decide) (by decide), hsB .P3 (by decide) (by decide), hsB .P5 (by decide) (by decide),
      hsB .V0 (by decide) (by decide), hsB .V2 (by decide) (by decide),
      Fin.sum_univ_three,
      hsT (t2P4_B3 0) (by decide) (by decide) (mB2 mm 0) (m0_2 0),
      hsT (t2P4_B3 1) (by decide) (by decide) (mB2 mm 1) (m0_2 1),
      hsT (t2P4_B3 2) (by decide) (by decide) (mB2 mm 2) (m0_2 2),
      hsT .P3 (by decide) (by decide) (mS1 mm) m0_s1,
      hsT .P5 (by decide) (by decide) (mS2 mm) m0_s2]
    ring)
  refine ⟨⟨S1, ?_⟩⟩
  change C1_0 + S1_var.c 0 = C1_0
  have hvar0 : S1_var.c 0 = 0 := by
    rw [QcSeries.c0_eq_eval_zero]
    have htz : (⟨tinyDiv [(.P4, (0 : ℤ_[7]), 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 :=
      Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
    have htzB : ∀ (B : Disk11) (x : ℤ_[7]),
        (⟨tinyDiv [(B, x, x)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 := fun B x =>
      Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
    simp only [htz, h7LocQ7_zero_left, sub_self, neg_zero, add_zero, zero_mul, mul_zero,
      Fin.sum_univ_three, htzB, h7LocQ7_zero_right, mB2, mS1, mS2]
  rw [hvar0, add_zero]

theorem disk_P4_elim (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div T2_0 : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2))
    (hT2_0 : IsChowWDiv 3 T2_0 (t2DenW (diskParam .P4 0).1 (diskParam .P4 0).2.1 (diskParam .P4 0).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P4 0).1 (diskParam .P4 0).2.1 (diskParam .P4 0).2.2))
    (hHess : qcHessPrim (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2 ≠ 0)
    (hDx : qfDx (diskParam .P4 m).1 (diskParam .P4 m).2.1 (diskParam .P4 m).2.2 ≠ 0)
    (h1 : qcH1 .P4 m T2_div hT2.deg = 0)
    (h2 : qcH2 .P4 m T2_div T3_div hT2.deg hT3.deg = 0) : False := by
  classical
  have hH2_49 := p4_H2_zero m hm T2_div T3_div hT2 hT3 h2
  rcases t2P4_direct_cert with ⟨m0_2, h0_2, h1_2, hm4_2, hs5_2, hT2_all⟩
  rcases secP4_cert with ⟨m0_s1, m0_s2, h0_s1, h1_s1, h0_s2, h1_s2, hm4_s1, hm4_s2, hs5_s1, hs5_s2, hsec_all⟩
  rcases toModSer5_coords .P4 with ⟨hx5, hy5, hz5⟩
  let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
  have hm0_s1_zero : m0_s1 = 0 := by
    apply eq_zero_of_evalPS_seven_mul_eq_zero _ m0_s1 _ _ h0_s1
    · unfold evalV_PS
      rw [Stage2.mapV_evalV]
      have hc : Stage2.mapV 1 PowerSeries.constantCoeff (Stage2.mapV 1 PowerSeries.C (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS)) =
          Stage2.mapV 1 PowerSeries.constantCoeff LsecPS := by funext e; simp [Stage2.mapV]
      rw [hc, ← PowerSeries.coeff_zero_eq_constantCoeff,
        (diskSpec .P3).coeff0_coords.1, (diskSpec .P3).coeff0_coords.2.1, (diskSpec .P3).coeff0_coords.2.2]
      dsimp only [LsecPS, secLineV1]
      rw [mapV_linFormV1, Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; simp only [diskSpec]; ring)]
      simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff,
        (diskSpec .P4).coeff0_coords.1, (diskSpec .P4).coeff0_coords.2.1, (diskSpec .P4).coeff0_coords.2.2]
      simp only [diskSpec]; ring
    · rw [← toZMod_comp_toZModPow 5 (by omega)]
      have h5 : toModSer5 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P3) =
          Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom secP4_Lsec5) (diskX5 .P3) (diskY5 .P3) (diskZ5 .P3) := by
        unfold evalV_PS; rw [Stage2.mapV_evalV, (toModSer5_coords .P3).1, (toModSer5_coords .P3).2.1, (toModSer5_coords .P3).2.2]
        congr 1; funext e
        change toModSer5 (PowerSeries.C (PowerSeries.constantCoeff (LsecPS e))) = modSer5ConstHom (secP4_Lsec5 e)
        rw [← secP4_hLsec5 e]; apply ModSer5.ext <;> simp [toModSer5, modSer5ConstHom, PowerSeries.coeff_zero_eq_constantCoeff, LsecPS]
      change mod5To7 (toModSer5 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P3)).c1 ≠ 0; rw [h5]; decide +kernel
  have hm0_s2_zero : m0_s2 = 0 := by
    apply eq_zero_of_evalPS_seven_mul_eq_zero _ m0_s2 _ _ h0_s2
    · unfold evalV_PS
      rw [Stage2.mapV_evalV]
      have hc : Stage2.mapV 1 PowerSeries.constantCoeff (Stage2.mapV 1 PowerSeries.C (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS)) =
          Stage2.mapV 1 PowerSeries.constantCoeff LsecPS := by funext e; simp [Stage2.mapV]
      rw [hc, ← PowerSeries.coeff_zero_eq_constantCoeff,
        (diskSpec .P5).coeff0_coords.1, (diskSpec .P5).coeff0_coords.2.1, (diskSpec .P5).coeff0_coords.2.2]
      dsimp only [LsecPS, secLineV1]
      rw [mapV_linFormV1, Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; simp only [diskSpec]; ring)]
      simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff,
        (diskSpec .P4).coeff0_coords.1, (diskSpec .P4).coeff0_coords.2.1, (diskSpec .P4).coeff0_coords.2.2]
      simp only [diskSpec]; ring
    · rw [← toZMod_comp_toZModPow 5 (by omega)]
      have h5 : toModSer5 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P5) =
          Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom secP4_Lsec5) (diskX5 .P5) (diskY5 .P5) (diskZ5 .P5) := by
        unfold evalV_PS; rw [Stage2.mapV_evalV, (toModSer5_coords .P5).1, (toModSer5_coords .P5).2.1, (toModSer5_coords .P5).2.2]
        congr 1; funext e
        change toModSer5 (PowerSeries.C (PowerSeries.constantCoeff (LsecPS e))) = modSer5ConstHom (secP4_Lsec5 e)
        rw [← secP4_hLsec5 e]; apply ModSer5.ext <;> simp [toModSer5, modSer5ConstHom, PowerSeries.coeff_zero_eq_constantCoeff, LsecPS]
      change mod5To7 (toModSer5 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P5)).c1 ≠ 0; rw [h5]; decide +kernel
  have hL0_5 : toModSer5 (lineL0 (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) = p4_l0_5 := by
    simp only [lineL0, map_add, map_mul, map_ofNat, hy5, hz5]; decide +kernel
  have hL1_5 : toModSer5 ((diskSpec .P4).xPS + (diskSpec .P4).yPS + (diskSpec .P4).zPS) = p4_l1_5 := by
    simp only [map_add, hx5, hy5, hz5]; decide +kernel
  have hz_5 : toModSer5 (diskSpec .P4).zPS = p4_z_5 := by rw [hz5]; decide +kernel
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p4_f4_Q2 p4_f4_Q2_eq (by decide) p4_f4_M5 p4_f4_M5_eq (by decide) with
    ⟨hf4_lt, hqF4_u, hqF4_M4, hqF4_c0, hf4_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p4_xmz_Q2 p4_xmz_Q2_eq (by decide) p4_xmz_M5 p4_xmz_M5_eq (by decide) with
    ⟨hxmz_lt, hqXmZ_u, hqXmZ_M4, hqXmZ_c0, hxmz_ev⟩
  let qF4 := divXPowPS 1 _ hf4_lt
  let qXmZ := divXPowPS 1 _ hxmz_lt
  let lsecPS := PowerSeries.C (diskSpec .P1).y0 * (diskSpec .P4).zPS - PowerSeries.C (diskSpec .P1).z0 * (diskSpec .P4).yPS
  let ltanPS := PowerSeries.C (diskSpec .P1).x0 * qfDx (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS +
    PowerSeries.C (diskSpec .P1).y0 * qfDy (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS +
    PowerSeries.C (diskSpec .P1).z0 * qfDz (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
  let l0PS := lineL0 (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS
  let l1PS := (diskSpec .P4).xPS + (diskSpec .P4).yPS + (diskSpec .P4).zPS
  let pU1 := lsecPS ^ 2 * qF4 ^ 3 * l0PS ^ 13
  let qU1 := (diskSpec .P4).zPS ^ 9 * ltanPS ^ 2 * qXmZ ^ 3 * l1PS ^ 9
  have hpU1_M2 : toModSerN 2 pU1 = p4_pU1_2 := by
    dsimp only [pU1, lsecPS, qF4, l0PS]
    simp only [map_mul, map_pow, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 secP4_hlsecP0),
      toModSerN_trunc_occ (by decide : 2 ≤ 4) hqF4_M4,
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hL0_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU1_M2 : toModSerN 2 qU1 = p4_qU1_2 := by
    dsimp only [qU1, ltanPS, qXmZ, l1PS]
    simp only [map_mul, map_pow, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hz_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 secP4_hltanA),
      toModSerN_trunc_occ (by decide : 2 ≤ 4) hqXmZ_M4,
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hL1_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU1_u : PadicInt.toZMod (PowerSeries.constantCoeff pU1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU1) = p4_pU1_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hpU1_M2
    rw [hc]; decide
  have hqU1_u : PadicInt.toZMod (PowerSeries.constantCoeff qU1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU1) = p4_qU1_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hqU1_M2
    rw [hc]; decide
  let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 (fPwCubicPS .P4 0) (t2P4_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
  let mS1 : ℤ_[7] → ℤ_[7] := fun mm => m0_s1 + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 1 LsecPS .P3 m0_s1 h0_s1 h1_s1)
  let mS2 : ℤ_[7] → ℤ_[7] := fun mm => m0_s2 + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 1 LsecPS .P5 m0_s2 h0_s2 h1_s2)
  let g1 : ℤ_[7] → ℤ_[7] := fun mm =>
    -trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P4 mm))) +
    log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU1 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU1 : ℚ_[7])) +
    4 * h7LocQ7 (ptDiv0Q7 .P4 mm) baseOffsetQ7 +
    2 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .P1) +
    5 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .P3) +
    2 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .P5) -
    3 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .V0) -
    3 * h7LocQ7 (ptDiv0Q7 .P4 mm) (baseAltQ7 .V2) -
    3 * ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(t2P4_B3 j, mB2 mm j, 0)], degDiv_tinyDiv _⟩ +
    2 * (h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(.P3, mS1 mm, 0)], degDiv_tinyDiv _⟩ +
         h7LocQ7 (ptDiv0Q7 .P4 mm) ⟨tinyDiv [(.P5, mS2 mm, 0)], degDiv_tinyDiv _⟩)
  let g : ℤ_[7] → ℤ_[7] := fun mm => 3 * g1 mm
  rcases p4_S1_series m0_2 h0_2 h1_2 m0_s1 m0_s2 h0_s1 h1_s1 h0_s2 h1_s2 pU1 qU1 hpU1_u hqU1_u with ⟨⟨S1, hS1_0⟩⟩
  let S : QcSeries g := (S1.zsmul 3).cast (by funext mm; change (3 : ℤ) • g1 mm = (3 : ℤ_[7]) * g1 mm; simp [zsmul_eq_mul])
  have hc0 : S.c 0 = 0 := by
    have hS0 : S.c 0 = (3 : ℤ_[7]) * S1.c 0 := by change (3 : ℤ) • S1.c 0 = _; simp [zsmul_eq_mul]
    rw [hS0, hS1_0]
    have hT2_0_sp : T2_0 = ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t2P4_B3 j) (m0_2 j))) 1 := by
      have h := (hT2_all 0 T2_0 hT2_0).1; simpa only [zero_mul, add_zero] using h
    exact p4_c0_zero m0_2 m0_s1 m0_s2 hm0_s1_zero hm0_s2_zero T2_0 hT2_0 hT2_0_sp qF4 qXmZ hqF4_c0 hqXmZ_c0
  have hmod49 : ∀ mm : ℤ_[7], mod5To49 (PadicInt.toZModPow 5 (g mm)) = 3 * p4H1_49 (mod5To49 (PadicInt.toZModPow 5 mm)) := fun mm =>
    p4_g1_mod49 m0_2 h0_2 h1_2 hm4_2 hs5_2 m0_s1 m0_s2 h0_s1 h1_s1 h0_s2 h1_s2 hm4_s1 hm4_s2 hs5_s1 hs5_s2 pU1 qU1 hpU1_u hqU1_u hpU1_M2 hqU1_M2 mm
  have hg_m : g m = 0 := by
    rcases hsec_all m (PadicInt.coe_ne_zero.mpr hHess) (PadicInt.coe_ne_zero.mpr hDx) with ⟨hsu, htu, _, _, _, _, hd_tan, hv_tan⟩
    have hg1_m : g1 m = 0 :=
      p4_H1_zero m hm T2_div hT2 hHess hDx h1 m0_2 h0_2 h1_2 (hT2_all m T2_div hT2).1
        m0_s1 m0_s2 h0_s1 h1_s1 h0_s2 h1_s2 ⟨hsu, htu, hd_tan, hv_tan⟩ qF4 qXmZ hqF4_u hqXmZ_u (hf4_ev m) (hxmz_ev m)
    change 3 * g1 m = 0; rw [hg1_m, mul_zero]
  have hgdiff : PadicInt.toZModPow 2 (g 1) - PadicInt.toZModPow 2 (g (-1)) = 7 * (2 * (1 : ZMod (7 ^ 2))) := by
    rw [← mod5To49_toZModPow5 (g 1), ← mod5To49_toZModPow5 (g (-1)), hmod49 1, hmod49 (-1)]
    have h1 : mod5To49 (PadicInt.toZModPow 5 (1 : ℤ_[7])) = 1 := by rw [map_one, map_one]
    have hm1 : mod5To49 (PadicInt.toZModPow 5 (-1 : ℤ_[7])) = -1 := by rw [map_neg, map_one, map_neg, map_one]
    rw [h1, hm1]; exact p4_g1_diff_mod49
  let f2 : ℤ_[7] → ℤ_[7] := fun mm => if mm = m then 0 else 1
  exact occupied_elim_direct_mod49 g f2 g S hc0 (fun _ _ h => h.1) (fun y => 3 * p4H1_49 y) p4H2_49
    (fun mm _ h0 => by rw [← hmod49 mm, h0, map_zero, map_zero])
    (fun mm _ h0 => by
      have heq : mm = m := by by_contra hne; simp [f2, hne] at h0
      subst heq; exact hH2_49)
    p4_uniq_mod49 1 (by decide) hgdiff m hm ⟨hg_m, by simp [f2]⟩

end BdmtvSplitCartan13.Stage4

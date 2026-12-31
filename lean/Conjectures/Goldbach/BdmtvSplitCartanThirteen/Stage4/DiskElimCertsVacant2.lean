import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertShared

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Vacant Residue Disks `V2` and `V3`

Zero-coupling elimination theorems (ZERO imports from `AwayInter*`):
- `disk_V2_elim`: `T₂` moving cubic + direct `tanRes` 2-split (`mod 49`).
- `disk_V3_elim`: `T₂` moving cubic + `T₃` moving cubic + moving tangent cubic cancelling
  `qcHessPrim` and `qfDx` identically (`mod 49`).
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

/-! ## Section 1: Vacant Disk `V2` (`H₁` mod `49`) -/

/-! ### Moving Cubic `t2V2` (`T2` on `V2`, `lam = 0`, `rlines = [0]`, `fix = [('P1', 3)]`, `B3 = ['P5', 'V1', 'V3']`) -/
private def t2V2_e0 : Stage2.V 3 ℤ := mkV3 0 1 3 0 0 0 0 0 0 0
private def t2V2_b : Fin 3 → Stage2.V 3 ℤ := ![
  mkV3 0 0 0 0 1 3 0 0 0 0,
  mkV3 (-3) (-12) 0 19 25 0 0 0 19 0,
  mkV3 3 12 0 0 32 0 0 0 0 57]
private def t2V2_invD5 : ModSer5 := ⟨14904, 827, 11309, 3856, 6953⟩
private def t2V2_pw5 : Fin 3 → ModSer5 := ![⟨10432, 9476, 5472, 5397, 4539⟩, ⟨7058, 13675, 5626, 13400, 4453⟩, ⟨4857, 3205, 13143, 14610, 12938⟩]
private def t2V2_qv5 : Fin 3 → ModSer5 := ![⟨14230, 4953, 9021, 13177, 2069⟩, ⟨452, 5274, 16382, 8258, 9669⟩, ⟨1794, 5629, 10952, 4133, 11663⟩]
private def t2V2_invDisc5 : ModSer5 := ⟨14877, 4650, 5431, 2120, 4559⟩
private def t2V2_va5 : Fin 3 → ModSer5 := ![⟨16494, 10927, 16431, 12197, 15570⟩, ⟨8862, 3848, 15677, 8738, 8745⟩, ⟨11325, 10991, 8587, 16231, 9055⟩]
private def t2V2_M5 : Matrix (Fin 3) (Fin 3) ModSer5 := ![![⟨10816, 8054, 213, 7409, 4199⟩, ⟨8349, 12185, 889, 15551, 12627⟩, ⟨12404, 5385, 728, 1160, 2537⟩], ![⟨2694, 7330, 2202, 8557, 10066⟩, ⟨7328, 1424, 14553, 1848, 14091⟩, ⟨14059, 3790, 14212, 16264, 514⟩], ![⟨5775, 5893, 4488, 7, 3612⟩, ⟨1171, 8727, 9119, 2548, 2400⟩, ⟨11263, 566, 1258, 10808, 3730⟩]]
private def t2V2_invM7 : Matrix (Fin 3) (Fin 3) (ZMod 7) := ![![1, 0, 1], ![0, 0, 4], ![5, 5, 4]]
private def t2V2_rhs5 : Fin 3 → ModSer5 := ![⟨819, 13052, 9039, 4833, 598⟩, ⟨97, 3277, 6234, 8442, 4935⟩, ⟨725, 16052, 15469, 16141, 4658⟩]
private def t2V2_beta5 : Fin 3 → ModSer5 := ![⟨1061, 9083, 3581, 15893, 3513⟩, ⟨9585, 8158, 8461, 14784, 6795⟩, ⟨1726, 10885, 12837, 2899, 14157⟩]
private def t2V2_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨10037, 8181, 13128, 14766, 5279⟩ ⟨6535, 15917, 2091, 8643, 4309⟩ ⟨3, 0, 0, 0, 0⟩ ⟨14045, 3739, 9496, 11984, 11456⟩ ⟨10199, 6722, 4031, 7665, 4553⟩ ⟨3183, 10442, 10743, 14065, 10539⟩ ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ ⟨14045, 3739, 9496, 11984, 11456⟩ ⟨14347, 15393, 9008, 13980, 213⟩
private def t2V2_fQ5 : ModSer5 := ⟨6200, 15981, 15277, 10395, 4386⟩
private def t2V2_fP05 : ModSer5 := ⟨10037, 8181, 13128, 14766, 5279⟩
private def t2V2_B3 : Fin 3 → Disk11 := ![.P5, .V1, .V3]
private def t2V2_m4 : Fin 3 → ℕ := ![233, 89, 554]
private def t2V2_s5 : Fin 3 → ModSer5 := ![⟨0, 5142, 4506, 10601, 13557⟩, ⟨0, 4279, 3518, 832, 1001⟩, ⟨0, 3147, 7292, 11312, 6507⟩]
private lemma t2V2_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2V2_e0) ∈
    Stage2.homSpace 3 (([0].map (RLineF ℚ_[7])).sum + ([(.P1, 3)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_vac [0] (by decide) [(.P1, 3)] (by decide) t2V2_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 t2V2_e0 1 (by decide) (mkV3 0 0 1 0 0 0 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P1_k 3 (by omega) t2V2_e0 hfQ (fun _ => by decide) (fun _ => by decide) (fun _ => by decide))
private lemma t2V2_hb_R (s : Fin 3) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2V2_b s)) ∈
    Stage2.homSpace 3 (([0].map (RLineF ℚ_[7])).sum + ([(.P1, 3)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_vac [0] (by decide) [(.P1, 3)] (by decide) (t2V2_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t2V2_b 0) 1 (by decide) (mkV3 0 0 0 0 0 1 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P1_k 3 (by omega) (t2V2_b 0) hfQ (fun _ => by decide) (fun _ => by decide) (fun _ => by decide))
  · exact mem_homSpace_vac [0] (by decide) [(.P1, 3)] (by decide) (t2V2_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t2V2_b 1) 1 (by decide) (mkV3 0 (-3) (-3) 3 10 1 0 0 3 1) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P1_k 3 (by omega) (t2V2_b 1) hfQ (fun _ => by decide) (fun _ => by decide) (fun _ => by decide))
  · exact mem_homSpace_vac [0] (by decide) [(.P1, 3)] (by decide) (t2V2_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t2V2_b 2) 1 (by decide) (mkV3 0 3 3 (-3) 9 (-1) 0 0 (-3) 18) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P1_k 3 (by omega) (t2V2_b 2) hfQ (fun _ => by decide) (fun _ => by decide) (fun _ => by decide))
private theorem t2V2_decomp (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 3 E (t2DenW (diskParam .V2 m).1 (diskParam .V2 m).2.1 (diskParam .V2 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .V2 m).1 (diskParam .V2 m).2.1 (diskParam .V2 m).2.2)) :
    ∃ (fQm fP0m : ℤ_[7]) (mB : Fin 3 → ℤ_[7]),
      PadicInt.toZMod fQm ≠ 0 ∧ PadicInt.toZMod fP0m ≠ 0 ∧
      PadicInt.toZModPow 5 fQm = evalModSer5AtSevenMul t2V2_fQ5 (PadicInt.toZModPow 5 m) ∧
      PadicInt.toZModPow 5 fP0m = evalModSer5AtSevenMul t2V2_fP05 (PadicInt.toZModPow 5 m) ∧
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2V2_m4 j) (t2V2_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .V2 m).1.support (subD0Q7 3 E hE.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .V2 m) (subD0Q7 3 E hE.deg) =
        log7 (((fQm : ℚ_[7]) / (((diskParam .V2 m).1 : ℚ_[7]) + (diskParam .V2 m).2.1 + (diskParam .V2 m).2.2) ^ 3) / (fP0m : ℚ_[7])) +
        (([0].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .V2 m) baseOffsetQ7 +
        ([0].map (fun l => h7LocQ7 (ptDiv0Q7 .V2 m) (rlineWDiv l))).sum -
        ([(.P1, 3)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .V2 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .V2 m) (baseAltQ7 (t2V2_B3 j)) +
          h7LocQ7 (ptDiv0Q7 .V2 m) ⟨tinyDiv [(t2V2_B3 j, mB j, 0)], degDiv_tinyDiv _⟩) := by
  rcases toModSer5_t2PwQv .V2 0 t2V2_invD5 (by decide +kernel) t2V2_pw5 t2V2_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hPw, hQv⟩
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT2ChowW (-t) 1 c (diskParam .V2 m).1 (diskParam .V2 m).2.1 (diskParam .V2 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t2_chow_poly_spec .V2 0 m; ⟨P, hP⟩
  refine moving_chow_cubic_cert (by omega) (by omega) .V2 0 (t2PwPS .V2 0) (t2QvPS .V2 0) t2V2_pw5 t2V2_qv5 t2V2_invDisc5 t2V2_va5
    hPw hQv (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) [0] [(.P1, 3)] t2V2_B3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) t2V2_e0 t2V2_b t2V2_he0_R t2V2_hb_R
    t2V2_M5 t2V2_rhs5 t2V2_beta5 t2V2_fA5
    (by dsimp only; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t2V2_M5 t2V2_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel)) (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel) t2V2_fQ5 t2V2_fP05
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) t2V2_m4 t2V2_s5
    (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [0] [(.P1, 3)] (t2V2_B3 j) m' (by fin_cases j <;> decide))
    m E _ _ hE (t2_chow_poly_spec .V2 0 m) ?_ ?_
  · refine disjoint_R_eff_E [0] [(.P1, 3)] E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 0 0 3 1 one_ne_zero goldLine_Q7_eq_smul_0
        (by simpa using t2ChowW_ne_zero_of_mod7 .V2 m 0 1 3 (by decide +kernel))).symm
    · intro bk hbk
      rcases List.mem_singleton.mp hbk with rfl
      exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .V2 .P1 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .V2 .P5 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V1 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .V2 .V1 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V3 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .V2 .V3 m m' 0 (by decide +kernel))

private def tanV2_L5 : Stage2.V 1 ModSer5 := Stage2.linFormV1 ⟨6182, 10180, 7509, 781, 8796⟩ ⟨1420, 2408, 8565, 10906, 1610⟩ ⟨12569, 10384, 6939, 11443, 8081⟩
private def tanV2_s5_1 : ModSer5 := ⟨0, 13474, 5129, 15135, 13016⟩
private def tanV2_s5_2 : ModSer5 := ⟨0, 485, 13525, 3966, 13436⟩
private def v2_f4_5 : ModSer5 := ⟨2080, 3915, 90, 13228, 13679⟩
private def v2_dx_5 : ModSer5 := ⟨6182, 10180, 7509, 781, 8796⟩
private def v2_l0_5 : ModSer5 := ⟨2374, 11130, 14801, 16772, 3108⟩
private def v2_hs_5 : ModSer5 := ⟨239, 10448, 3452, 7739, 10269⟩
private def v2_psi1N5 : ModSer5 := ⟨9360, 9822, 6484, 9825, 13688⟩
private def v2_psi1D5 : ModSer5 := ⟨8758, 1164, 1110, 5281, 3698⟩
private def v2_L1_5 : ModSer5 := ⟨11999, 9313, 10536, 11193, 1036⟩

private lemma toModSer5_tanL_V2 : ∀ e,
    toModSer5 (tanLineCoordsV1 (diskSpec .V2).xPS (diskSpec .V2).yPS (diskSpec .V2).zPS e) = tanV2_L5 e := by
  rcases toModSer5_coords .V2 with ⟨hx, hy, hz⟩
  have hmap : Stage2.mapV 1 toModSer5 (tanLineCoordsV1 (diskSpec .V2).xPS (diskSpec .V2).yPS (diskSpec .V2).zPS) = tanV2_L5 := by
    have h1 : Stage2.mapV 1 toModSer5 (tanLineCoordsV1 (diskSpec .V2).xPS (diskSpec .V2).yPS (diskSpec .V2).zPS) =
        tanLineCoordsV1 (diskX5 .V2) (diskY5 .V2) (diskZ5 .V2) := by
      unfold tanLineCoordsV1 Stage2.linFormV1
      simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV, qfDx, qfDy, qfDz,
        map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, hx, hy, hz]
    rw [h1]; decide +kernel
  exact fun e => congrFun hmap e

private def v2Base49 (B : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (h7BaseDiv0BaseAlt5 B .V2) + h7TinyBaseAlt49 B .V2 y

private def v2Tiny49 (B : Disk11) (yB : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  h7TinyBaseAlt49 .V2 B yB - h7TinyBaseAlt49 .P0 B yB

private def v2H1_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  let mT2_0 := henselM49 (t2V2_m4 0) (t2V2_s5 0) y
  let mT2_1 := henselM49 (t2V2_m4 1) (t2V2_s5 1) y
  let mT2_2 := henselM49 (t2V2_m4 2) (t2V2_s5 2) y
  let fQ := mod5To49 t2V2_fQ5.c0 + 7 * mod5To49 t2V2_fQ5.c1 * y
  let fP0 := mod5To49 t2V2_fP05.c0 + 7 * mod5To49 t2V2_fP05.c1 * y
  let l1 := mod5To49 v2_L1_5.c0 + 7 * mod5To49 v2_L1_5.c1 * y
  let hOff := mod5To49 (h7BaseDiv0BaseOffset5 .V2) + h7TinyBaseOffset49 .V2 y
  let hT2 := log7Mod49 (fQ * (l1 ^ 3 * fP0)⁻¹) + (-2 : ZMod (7 ^ 2)) * hOff - 3 * v2Base49 .P1 y -
    ((v2Base49 .P5 y + v2Tiny49 .P5 mT2_0) + (v2Base49 .V1 y + v2Tiny49 .V1 mT2_1) + (v2Base49 .V3 y + v2Tiny49 .V3 mT2_2))
  let mt1 := henselM49 192 tanV2_s5_1 y
  let mt2 := henselM49 1520 tanV2_s5_2 y
  let hTan := v2Base49 .P2 y + v2Tiny49 .P2 mt1 + v2Base49 .V3 y + v2Tiny49 .V3 mt2
  let hE1 := 3 * hT2 - hTan + 3 * v2Base49 .P1 y + 3 * v2Base49 .P4 y
  let p1N := mod5To49 v2_psi1N5.c0 + 7 * mod5To49 v2_psi1N5.c1 * y
  let p1D := mod5To49 v2_psi1D5.c0 + 7 * mod5To49 v2_psi1D5.c1 * y;
  -hE1 + log7Mod49 (p1N * p1D⁻¹) - globalQ1Disk49 .V2 y

private lemma v2_no_root_mod49 : ∀ y : ZMod (7 ^ 2), v2H1_49 y ≠ 0 := by decide +kernel

/-- **Vacant Disk `V2` Elimination**: no rational point lies in the residue disk `V2`. -/
theorem disk_V2_elim (m : ℤ_[7]) (T2_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .V2 m).1 (diskParam .V2 m).2.1 (diskParam .V2 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .V2 m).1 (diskParam .V2 m).2.1 (diskParam .V2 m).2.2))
    (h1 : qcH1 .V2 m T2_div hT2.deg = 0) : False := by
  obtain ⟨y, hy⟩ : ∃ y : ZMod (7 ^ 2), mod5To49 (PadicInt.toZModPow 5 m) = y := ⟨_, rfl⟩
  rcases t2V2_decomp m T2_div hT2 with ⟨fQm, fP0m, mT2, hfQm_u, hfP0m_u, hfQm5, hfP0m5, hmT2_4, hd_T2, hv_T2⟩
  rcases direct_tanRes_hensel .V2 .P2 .V3 (by decide) (by decide) (by decide) (by decide) (by decide)
    tanV2_L5 toModSer5_tanL_V2 192 1520 tanV2_s5_1 tanV2_s5_2 rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) m with
    ⟨mt1, mt2, hd_tan, hv_tan, hmt1_4, hmt2_4⟩
  rcases toModSer5_coords .V2 with ⟨hxV2, hyV2, hzV2⟩
  have hL1_ms5 : toModSer5 ((diskSpec .V2).xPS + (diskSpec .V2).yPS + (diskSpec .V2).zPS) = v2_L1_5 := by
    simp only [map_add, hxV2, hyV2, hzV2]; decide +kernel
  have hf4_ms5 : toModSer5 (qcF4Prim (diskSpec .V2).xPS (diskSpec .V2).yPS (diskSpec .V2).zPS) = v2_f4_5 := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV2, hyV2, hzV2]; decide +kernel
  have hdx_ms5 : toModSer5 (qfDx (diskSpec .V2).xPS (diskSpec .V2).yPS (diskSpec .V2).zPS) = v2_dx_5 := by
    simp only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV2, hyV2, hzV2]; decide +kernel
  have hl0_ms5 : toModSer5 (lineL0 (diskSpec .V2).xPS (diskSpec .V2).yPS (diskSpec .V2).zPS) = v2_l0_5 := by
    simp only [lineL0, map_add, map_mul, map_ofNat, hyV2, hzV2]; decide +kernel
  have hhs_ms5 : toModSer5 (qcHessPrim (diskSpec .V2).xPS (diskSpec .V2).yPS (diskSpec .V2).zPS) = v2_hs_5 := by
    simp only [qcHessPrim, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV2, hyV2, hzV2]; decide +kernel
  have hpsi1N_ms5 : toModSer5 (qcPsi1Num (diskSpec .V2).xPS (diskSpec .V2).yPS (diskSpec .V2).zPS) = v2_psi1N5 := by
    simp only [qcPsi1Num, map_mul, map_pow, hf4_ms5, hdx_ms5, hl0_ms5]; decide +kernel
  have hpsi1D_ms5 : toModSer5 (qcPsi1Den (diskSpec .V2).xPS (diskSpec .V2).yPS (diskSpec .V2).zPS) = v2_psi1D5 := by
    simp only [qcPsi1Den, lineL1, map_mul, map_pow, hzV2, hhs_ms5, hL1_ms5]; decide +kernel
  have h0 := congrArg (fun x => mod5To49 (PadicInt.toZModPow 5 x)) h1
  rw [map_zero, map_zero] at h0
  apply v2_no_root_mod49 y; rw [← h0]
  unfold qcH1
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .V2 .P1 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .V2 .P4 (by decide) (by decide) m
  have hd_3T2 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_T2
  have hd_a := disjoint_support_sub hd_3T2 hd_tan
  have hd_3P1 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P1
  have hd_3P4 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P4
  have hd_b := disjoint_support_add hd_a hd_3P1
  rw [Eclean1Q7_eq, h7LocQ7_add_right hd_b hd_3P4, h7LocQ7_add_right hd_a hd_3P1,
    h7LocQ7_sub_right hd_3T2 hd_tan, h7LocQ7_zsmul_right 3 hd_T2, h7LocQ7_zsmul_right 3 hd_P1,
    h7LocQ7_zsmul_right 3 hd_P4]
  have hbase49 : ∀ (B : Disk11) (hBV : .V2 ≠ B) (hB0 : B ≠ .P0),
      mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V2 m) (baseAltQ7 B))) = v2Base49 B y := fun B hBV hB0 => by
    rw [toZModPow5_h7LocQ7_ptDiv0_baseAlt .V2 B hBV hB0 m, map_add, mod5To49_h7TinyBaseAlt5, hy]; rfl
  let l1m : ℤ_[7] := (diskParam .V2 m).1 + (diskParam .V2 m).2.1 + (diskParam .V2 m).2.2
  have hl1m_eq : l1m = evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec .V2).xPS + (diskSpec .V2).yPS + (diskSpec .V2).zPS) := by
    simp only [l1m, map_add]; rfl
  have hl1m_u : PadicInt.toZMod l1m ≠ 0 := by rw [hl1m_eq, toZMod_evalPS_of_ms5 hL1_ms5 m]; decide
  have hlog_eq : ((fQm : ℚ_[7]) / (((diskParam .V2 m).1 : ℚ_[7]) + (diskParam .V2 m).2.1 + (diskParam .V2 m).2.2) ^ 3) / (fP0m : ℚ_[7]) =
      (fQm : ℚ_[7]) / ((l1m ^ 3 * fP0m : ℤ_[7]) : ℚ_[7]) := by
    have h1' : (((diskParam .V2 m).1 : ℚ_[7]) + (diskParam .V2 m).2.1 + (diskParam .V2 m).2.2) = (l1m : ℚ_[7]) := by simp [l1m]
    rw [h1', PadicInt.coe_mul, PadicInt.coe_pow, div_div]
  have hden_u : PadicInt.toZMod (l1m ^ 3 * fP0m) ≠ 0 := by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 3 hl1m_u) hfP0m_u
  have hfQm_49 : mod5To49 (PadicInt.toZModPow 5 fQm) = mod5To49 t2V2_fQ5.c0 + 7 * mod5To49 t2V2_fQ5.c1 * y := by
    rw [hfQm5]; unfold evalModSer5AtSevenMul; simp only [map_add, map_mul, map_pow, map_ofNat, hy]
    have h72 : (7 : ZMod (7 ^ 2)) ^ 2 = 0 := by decide
    have h73 : (7 : ZMod (7 ^ 2)) ^ 3 = 0 := by decide
    have h74 : (7 : ZMod (7 ^ 2)) ^ 4 = 0 := by decide
    rw [mul_pow, mul_pow, mul_pow, h72, h73, h74]; ring
  have hfP0m_49 : mod5To49 (PadicInt.toZModPow 5 fP0m) = mod5To49 t2V2_fP05.c0 + 7 * mod5To49 t2V2_fP05.c1 * y := by
    rw [hfP0m5]; unfold evalModSer5AtSevenMul; simp only [map_add, map_mul, map_pow, map_ofNat, hy]
    have h72 : (7 : ZMod (7 ^ 2)) ^ 2 = 0 := by decide
    have h73 : (7 : ZMod (7 ^ 2)) ^ 3 = 0 := by decide
    have h74 : (7 : ZMod (7 ^ 2)) ^ 4 = 0 := by decide
    rw [mul_pow, mul_pow, mul_pow, h72, h73, h74]; ring
  have hr0 : h7LocQ7 (ptDiv0Q7 .V2 m) (rlineWDiv 0) = 0 := by simp [rlineWDiv, h7LocQ7_symm, h7LocQ7_zero_left]
  have hT2_log49 : mod5To49 (PadicInt.toZModPow 5 (log7 ((fQm : ℚ_[7]) / ((l1m ^ 3 * fP0m : ℤ_[7]) : ℚ_[7])))) =
      log7Mod49 ((mod5To49 t2V2_fQ5.c0 + 7 * mod5To49 t2V2_fQ5.c1 * y) *
        ((mod5To49 v2_L1_5.c0 + 7 * mod5To49 v2_L1_5.c1 * y) ^ 3 * (mod5To49 t2V2_fP05.c0 + 7 * mod5To49 t2V2_fP05.c1 * y))⁻¹) := by
    rw [mod5To49_log7_div_Z7 _ _ hfQm_u hden_u, map_mul, map_mul, map_pow, map_pow, hl1m_eq,
      mod5To49_evalPS_seven_mul _ _ hL1_ms5 m, hfQm_49, hfP0m_49, hy]
  have hT2_49 : mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V2 m) (subD0Q7 3 T2_div hT2.deg))) =
      log7Mod49 ((mod5To49 t2V2_fQ5.c0 + 7 * mod5To49 t2V2_fQ5.c1 * y) *
        ((mod5To49 v2_L1_5.c0 + 7 * mod5To49 v2_L1_5.c1 * y) ^ 3 * (mod5To49 t2V2_fP05.c0 + 7 * mod5To49 t2V2_fP05.c1 * y))⁻¹) +
      (-2 : ZMod (7 ^ 2)) * (mod5To49 (h7BaseDiv0BaseOffset5 .V2) + h7TinyBaseOffset49 .V2 y) - 3 * v2Base49 .P1 y -
      ((v2Base49 .P5 y + v2Tiny49 .P5 (henselM49 (t2V2_m4 0) (t2V2_s5 0) y)) +
       (v2Base49 .V1 y + v2Tiny49 .V1 (henselM49 (t2V2_m4 1) (t2V2_s5 1) y)) +
       (v2Base49 .V3 y + v2Tiny49 .V3 (henselM49 (t2V2_m4 2) (t2V2_s5 2) y))) := by
    rw [hv_T2, hlog_eq, Fin.sum_univ_three]
    simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.cast_one, hr0, t2V2_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      map_sub, map_add, map_mul, map_intCast, map_ofNat, hT2_log49,
      toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To49_h7TinyBaseOffset5,
      hbase49 .P1 (by decide) (by decide), hbase49 .P5 (by decide) (by decide),
      hbase49 .V1 (by decide) (by decide), hbase49 .V3 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V2 .P5 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V2 .V1 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V2 .V3 (by decide) (by decide),
      mod5To49_eq_henselM49 (hmT2_4 0), mod5To49_eq_henselM49 (hmT2_4 1), mod5To49_eq_henselM49 (hmT2_4 2), hy]
    unfold v2Tiny49; ring
  have htan_49 : mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V2 m) (subD0Q7 2 (tanResDivQ7 .V2 m) (degDiv_tanResDivQ7 .V2 m)))) =
      v2Base49 .P2 y + v2Tiny49 .P2 (henselM49 192 tanV2_s5_1 y) +
      v2Base49 .V3 y + v2Tiny49 .V3 (henselM49 1520 tanV2_s5_2 y) := by
    rw [hv_tan, map_add, map_add, map_add, map_add, map_add, map_add,
      hbase49 .P2 (by decide) (by decide), hbase49 .V3 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V2 .P2 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V2 .V3 (by decide) (by decide),
      mod5To49_eq_henselM49 hmt1_4, mod5To49_eq_henselM49 hmt2_4, hy]; rfl
  have hp1N_eq : qcPsi1Num (diskParam .V2 m).1 (diskParam .V2 m).2.1 (diskParam .V2 m).2.2 =
      evalPS (7 * m) (dvd_mul_right 7 m) (qcPsi1Num (diskSpec .V2).xPS (diskSpec .V2).yPS (diskSpec .V2).zPS) := by
    simp only [qcPsi1Num, qcF4Prim, qfDx, lineL0, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
  have hp1D_eq : qcPsi1Den (diskParam .V2 m).1 (diskParam .V2 m).2.1 (diskParam .V2 m).2.2 =
      evalPS (7 * m) (dvd_mul_right 7 m) (qcPsi1Den (diskSpec .V2).xPS (diskSpec .V2).yPS (diskSpec .V2).zPS) := by
    simp only [qcPsi1Den, qcHessPrim, lineL1, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
  have hu1N : PadicInt.toZMod (qcPsi1Num (diskParam .V2 m).1 (diskParam .V2 m).2.1 (diskParam .V2 m).2.2) ≠ 0 := by
    rw [hp1N_eq, toZMod_evalPS_of_ms5 hpsi1N_ms5 m]; decide
  have hu1D : PadicInt.toZMod (qcPsi1Den (diskParam .V2 m).1 (diskParam .V2 m).2.1 (diskParam .V2 m).2.2) ≠ 0 := by
    rw [hp1D_eq, toZMod_evalPS_of_ms5 hpsi1D_ms5 m]; decide
  have hpsi1_log49 : mod5To49 (PadicInt.toZModPow 5 (log7 (qcPsi1Q7 .V2 m))) =
      log7Mod49 ((mod5To49 v2_psi1N5.c0 + 7 * mod5To49 v2_psi1N5.c1 * y) *
        (mod5To49 v2_psi1D5.c0 + 7 * mod5To49 v2_psi1D5.c1 * y)⁻¹) := by
    unfold qcPsi1Q7; rw [mod5To49_log7_div_Z7 _ _ hu1N hu1D, hp1N_eq, hp1D_eq,
      mod5To49_evalPS_seven_mul _ _ hpsi1N_ms5 m, mod5To49_evalPS_seven_mul _ _ hpsi1D_ms5 m, hy]
  simp only [map_sub, map_add, map_neg, map_mul, map_intCast, hpsi1_log49,
    toZModPow5_trueGlobalQ1_disk, mod5To49_globalQ1Disk5, hy,
    hT2_49, htan_49, hbase49 .P1 (by decide) (by decide), hbase49 .P4 (by decide) (by decide)]
  unfold v2H1_49; ring

/-! ## Section 2: Vacant Disk `V3` (`H₁` and `H₂` mod `49` with exact `qcHessPrim` cancellation) -/

/-! ### Moving Cubic `t2V3` (`T2` on `V3`, `lam = 0`, `rlines = [2]`, `fix = [('P1', 1), ('P4', 1), ('P5', 1)]`, `B3 = ['P2', 'P3', 'V2']`) -/
private def t2V3_e0 : Stage2.V 3 ℤ := mkV3 (-1) 1 0 0 (-1) 1 0 0 0 0
private def t2V3_b : Fin 3 → Stage2.V 3 ℤ := ![
  mkV3 (-1) 2 3 (-3) (-2) 0 0 1 0 0,
  mkV3 (-1) 1 3 (-2) (-2) 0 0 0 1 0,
  mkV3 (-1) 1 2 (-2) (-1) 0 0 0 0 1]
private def t2V3_invD5 : ModSer5 := ⟨11310, 192, 4378, 10693, 16015⟩
private def t2V3_pw5 : Fin 3 → ModSer5 := ![⟨9800, 3763, 8704, 6786, 12301⟩, ⟨10067, 9388, 9173, 13287, 10185⟩, ⟨3007, 11997, 3798, 16223, 9785⟩]
private def t2V3_qv5 : Fin 3 → ModSer5 := ![⟨5596, 11083, 992, 5556, 13665⟩, ⟨1358, 4287, 15003, 2638, 3762⟩, ⟨437, 2912, 1373, 526, 15206⟩]
private def t2V3_invDisc5 : ModSer5 := ⟨16797, 15065, 9411, 16536, 598⟩
private def t2V3_va5 : Fin 3 → ModSer5 := ![⟨14157, 5176, 15031, 3040, 5936⟩, ⟨446, 11543, 6617, 9107, 7407⟩, ⟨2219, 16783, 15112, 9059, 5331⟩]
private def t2V3_M5 : Matrix (Fin 3) (Fin 3) ModSer5 := ![![⟨3887, 13840, 16435, 3562, 10673⟩, ⟨11629, 8741, 9612, 3517, 3878⟩, ⟨6520, 13589, 14891, 5501, 15899⟩], ![⟨3566, 9318, 11158, 6513, 10157⟩, ⟨15990, 11157, 2232, 14914, 3849⟩, ⟨1211, 8839, 12301, 13131, 16242⟩], ![⟨11306, 7848, 13627, 16230, 574⟩, ⟨3086, 5267, 1216, 10168, 13781⟩, ⟨7028, 7954, 11682, 12076, 8659⟩]]
private def t2V3_invM7 : Matrix (Fin 3) (Fin 3) (ZMod 7) := ![![0, 3, 6], ![0, 3, 5], ![5, 3, 2]]
private def t2V3_rhs5 : Fin 3 → ModSer5 := ![⟨16166, 933, 4506, 14069, 6644⟩, ⟨11084, 6790, 2682, 362, 3476⟩, ⟨9261, 2638, 7498, 7947, 833⟩]
private def t2V3_beta5 : Fin 3 → ModSer5 := ![⟨5455, 14166, 8586, 9693, 4695⟩, ⟨5686, 3310, 13460, 10445, 1550⟩, ⟨3104, 8707, 10230, 1156, 12380⟩]
private def t2V3_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨2561, 7431, 1338, 12320, 14989⟩ ⟨2894, 6735, 7248, 14180, 6513⟩ ⟨6017, 2614, 2563, 12305, 9881⟩ ⟨16476, 696, 10897, 14947, 8476⟩ ⟨8227, 6762, 12906, 8989, 8744⟩ ⟨1, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ ⟨5455, 14166, 8586, 9693, 4695⟩ ⟨5686, 3310, 13460, 10445, 1550⟩ ⟨3104, 8707, 10230, 1156, 12380⟩
private def t2V3_fQ5 : ModSer5 := ⟨11950, 1735, 7583, 7230, 5199⟩
private def t2V3_fP05 : ModSer5 := ⟨2561, 7431, 1338, 12320, 14989⟩
private def t2V3_B3 : Fin 3 → Disk11 := ![.P2, .P3, .V2]
private def t2V3_m4 : Fin 3 → ℕ := ![2354, 1191, 381]
private def t2V3_s5 : Fin 3 → ModSer5 := ![⟨0, 13703, 4248, 10544, 4493⟩, ⟨0, 16025, 7852, 691, 13174⟩, ⟨0, 10721, 2053, 5759, 12978⟩]
private lemma t2V3_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2V3_e0) ∈
    Stage2.homSpace 3 (([2].map (RLineF ℚ_[7])).sum + ([(.P1, 1), (.P4, 1), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_vac [2] (by decide) [(.P1, 1), (.P4, 1), (.P5, 1)] (by decide) t2V3_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 2 t2V3_e0 1 (by decide) (mkV3 0 0 (-1) 0 0 1 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P1 0 1 0 1 (by simpa using rat_coords_P1) t2V3_e0 hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) t2V3_e0 hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) t2V3_e0 hfQ (by decide))
private lemma t2V3_hb_R (s : Fin 3) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2V3_b s)) ∈
    Stage2.homSpace 3 (([2].map (RLineF ℚ_[7])).sum + ([(.P1, 1), (.P4, 1), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_vac [2] (by decide) [(.P1, 1), (.P4, 1), (.P5, 1)] (by decide) (t2V3_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 2 (t2V3_b 0) 1 (by decide) (mkV3 0 0 0 (-1) 2 0 0 0 (-2) 1) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P1 0 1 0 1 (by simpa using rat_coords_P1) (t2V3_b 0) hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t2V3_b 0) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t2V3_b 0) hfQ (by decide))
  · exact mem_homSpace_vac [2] (by decide) [(.P1, 1), (.P4, 1), (.P5, 1)] (by decide) (t2V3_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 2 (t2V3_b 1) 1 (by decide) (mkV3 0 0 0 (-1) 1 0 0 0 (-1) 1) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P1 0 1 0 1 (by simpa using rat_coords_P1) (t2V3_b 1) hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t2V3_b 1) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t2V3_b 1) hfQ (by decide))
  · exact mem_homSpace_vac [2] (by decide) [(.P1, 1), (.P4, 1), (.P5, 1)] (by decide) (t2V3_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 2 (t2V3_b 2) 1 (by decide) (mkV3 0 0 0 (-1) 1 (-1) 0 0 (-1) 2) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P1 0 1 0 1 (by simpa using rat_coords_P1) (t2V3_b 2) hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (t2V3_b 2) hfQ (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) (t2V3_b 2) hfQ (by decide))
private theorem t2V3_decomp (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 3 E (t2DenW (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2)) :
    ∃ (fQm fP0m : ℤ_[7]) (mB : Fin 3 → ℤ_[7]),
      PadicInt.toZMod fQm ≠ 0 ∧ PadicInt.toZMod fP0m ≠ 0 ∧
      PadicInt.toZModPow 5 fQm = evalModSer5AtSevenMul t2V3_fQ5 (PadicInt.toZModPow 5 m) ∧
      PadicInt.toZModPow 5 fP0m = evalModSer5AtSevenMul t2V3_fP05 (PadicInt.toZModPow 5 m) ∧
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2V3_m4 j) (t2V3_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .V3 m).1.support (subD0Q7 3 E hE.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .V3 m) (subD0Q7 3 E hE.deg) =
        log7 (((fQm : ℚ_[7]) / (((diskParam .V3 m).1 : ℚ_[7]) + (diskParam .V3 m).2.1 + (diskParam .V3 m).2.2) ^ 3) / (fP0m : ℚ_[7])) +
        (([2].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .V3 m) baseOffsetQ7 +
        ([2].map (fun l => h7LocQ7 (ptDiv0Q7 .V3 m) (rlineWDiv l))).sum -
        ([(.P1, 1), (.P4, 1), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 (t2V3_B3 j)) +
          h7LocQ7 (ptDiv0Q7 .V3 m) ⟨tinyDiv [(t2V3_B3 j, mB j, 0)], degDiv_tinyDiv _⟩) := by
  rcases toModSer5_t2PwQv .V3 0 t2V3_invD5 (by decide +kernel) t2V3_pw5 t2V3_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hPw, hQv⟩
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT2ChowW (-t) 1 c (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t2_chow_poly_spec .V3 0 m; ⟨P, hP⟩
  refine moving_chow_cubic_cert (by omega) (by omega) .V3 0 (t2PwPS .V3 0) (t2QvPS .V3 0) t2V3_pw5 t2V3_qv5 t2V3_invDisc5 t2V3_va5
    hPw hQv (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) [2] [(.P1, 1), (.P4, 1), (.P5, 1)] t2V3_B3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) t2V3_e0 t2V3_b t2V3_he0_R t2V3_hb_R
    t2V3_M5 t2V3_rhs5 t2V3_beta5 t2V3_fA5
    (by dsimp only; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t2V3_M5 t2V3_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel)) (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel) t2V3_fQ5 t2V3_fP05
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) t2V3_m4 t2V3_s5
    (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [2] [(.P1, 1), (.P4, 1), (.P5, 1)] (t2V3_B3 j) m' (by fin_cases j <;> decide))
    m E _ _ hE (t2_chow_poly_spec .V3 0 m) ?_ ?_
  · refine disjoint_R_eff_E [2] [(.P1, 1), (.P4, 1), (.P5, 1)] E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      have h2ne : (2 : ℚ_[7]) ≠ 0 := by norm_num
      have hcw : qcT2ChowW (-((2 : ℚ_[7])⁻¹)) 1 0 (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2 ≠ 0 := by
        intro h0; apply t2ChowW_ne_zero_of_mod7 .V3 m 1 (-2) 0 (by decide +kernel)
        have hs : qcT2ChowW (1 : ℚ_[7]) (-2) 0 (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2 =
            (-2 : ℚ_[7]) ^ 3 * qcT2ChowW (-((2 : ℚ_[7])⁻¹)) 1 0 (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2 := by
          unfold qcT2ChowW; field_simp [h2ne]; ring
        rw [show ((1 : ℤ) : ℚ_[7]) = 1 by norm_num, show ((-2 : ℤ) : ℚ_[7]) = -2 by norm_num, show ((0 : ℤ) : ℚ_[7]) = 0 by norm_num, hs, h0, mul_zero]
      exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 2 (2 : ℚ_[7])⁻¹ 0 (-2) (by norm_num) goldLine_Q7_eq_smul_2 hcw).symm
    · intro bk hbk
      rcases List.mem_cons.mp hbk with rfl | hbk
      · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .V3 .P1 m 0 0 (by decide +kernel))
      rcases List.mem_cons.mp hbk with rfl | hbk
      · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .V3 .P4 m 0 0 (by decide +kernel))
      · rcases List.mem_singleton.mp hbk with rfl
        exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .V3 .P5 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .V3 .P2 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P3 m' (1 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .V3 .P3 m m' 1 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V2 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .V3 .V2 m m' 0 (by decide +kernel))

/-! ### Moving Cubic `t3V3` (`T3` on `V3`, `lam = 0`, `rlines = [3]`, `fix = [('P1', 2)]`, `B3 = ['P3', 'P5', 'V1']`) -/
private def t3V3_e0 : Stage2.V 3 ℤ := mkV3 (-1) (-1) 2 0 0 0 0 0 0 0
private def t3V3_b : Fin 4 → Stage2.V 3 ℤ := ![
  mkV3 0 (-1) 0 (-1) 2 0 0 0 0 0,
  mkV3 (-1) (-2) 0 (-1) 0 4 0 0 0 0,
  mkV3 (-1) (-6) 0 (-21) 0 0 0 0 4 0,
  mkV3 (-1) (-4) 0 (-11) 0 0 0 0 0 4]
private def t3V3_invD5 : ModSer5 := ⟨14865, 7255, 8119, 3906, 414⟩
private def t3V3_g5 : Fin 15 → ModSer5 := ![⟨1, 0, 0, 0, 0⟩, ⟨12382, 2031, 12595, 3212, 4968⟩, ⟨2643, 11029, 8399, 475, 2963⟩, ⟨1594, 3957, 6669, 12932, 11477⟩, ⟨3147, 1754, 3231, 8588, 14376⟩, ⟨16066, 11893, 8022, 3225, 16619⟩, ⟨7808, 10585, 7254, 1808, 15255⟩, ⟨5198, 4256, 2262, 717, 449⟩, ⟨4919, 11503, 9422, 12432, 15973⟩, ⟨12682, 5306, 7953, 676, 14738⟩, ⟨5613, 14123, 1278, 7156, 13384⟩, ⟨6859, 8484, 10220, 51, 13498⟩, ⟨15904, 1636, 11979, 1113, 2105⟩, ⟨13624, 1392, 10960, 2547, 15849⟩, ⟨7759, 2702, 5432, 14239, 14159⟩]
private def t3V3_pw5 : Fin 4 → ModSer5 := ![⟨7759, 2702, 5432, 14239, 14159⟩, ⟨903, 15171, 4828, 15694, 14702⟩, ⟨12682, 5306, 7953, 676, 14738⟩, ⟨741, 4914, 8785, 13582, 188⟩]
private def t3V3_qv5 : Fin 4 → ModSer5 := ![⟨3183, 15415, 5847, 14260, 958⟩, ⟨5613, 14123, 1278, 7156, 13384⟩, ⟨8999, 6222, 9553, 14999, 1552⟩, ⟨12382, 2031, 12595, 3212, 4968⟩]
private def t3V3_invDisc5 : ModSer5 := ⟨15619, 4260, 12933, 14755, 15908⟩
private def t3V3_va5 : Fin 4 → ModSer5 := ![⟨12292, 1205, 847, 15478, 3979⟩, ⟨9878, 4415, 11931, 3600, 476⟩, ⟨15443, 16696, 10469, 14609, 13050⟩, ⟨13952, 9561, 1708, 419, 8786⟩]
private def t3V3_M5 : Matrix (Fin 4) (Fin 4) ModSer5 := ![![⟨16761, 1261, 16492, 10398, 10555⟩, ⟨15646, 1317, 15401, 4106, 4376⟩, ⟨15442, 15804, 10282, 14813, 1223⟩, ⟨16792, 617, 388, 11004, 6583⟩], ![⟨12323, 8524, 661, 10517, 4342⟩, ⟨16275, 15099, 2958, 16495, 6671⟩, ⟨11061, 15627, 9783, 1257, 8650⟩, ⟨14751, 7681, 12505, 9683, 4017⟩], ![⟨16123, 1157, 14255, 1271, 13316⟩, ⟨10077, 13134, 1067, 8251, 7768⟩, ⟨5825, 6086, 11380, 5827, 16007⟩, ⟨1611, 12234, 4985, 7144, 10505⟩], ![⟨7141, 9674, 14774, 16486, 5940⟩, ⟨6759, 11763, 7943, 1522, 15612⟩, ⟨9198, 10569, 14086, 11657, 5740⟩, ⟨3837, 16471, 12159, 10024, 1307⟩]]
private def t3V3_invM7 : Matrix (Fin 4) (Fin 4) (ZMod 7) := ![![2, 3, 4, 6], ![0, 6, 1, 1], ![5, 4, 4, 0], ![5, 1, 6, 5]]
private def t3V3_rhs5 : Fin 4 → ModSer5 := ![⟨4226, 8354, 13962, 2452, 10267⟩, ⟨8815, 8157, 6450, 8467, 7908⟩, ⟨8738, 12349, 5150, 12913, 8604⟩, ⟨15869, 8539, 13260, 12582, 3557⟩]
private def t3V3_beta5 : Fin 4 → ModSer5 := ![⟨15830, 8605, 6561, 12427, 9968⟩, ⟨8708, 3984, 13866, 6757, 16092⟩, ⟨11829, 16414, 14975, 2163, 13016⟩, ⟨6927, 6824, 10420, 10598, 10296⟩]
private def t3V3_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨6149, 6392, 11160, 14096, 11017⟩ ⟨2527, 8910, 2247, 2724, 6638⟩ ⟨2, 0, 0, 0, 0⟩ ⟨3803, 4635, 4267, 3692, 7523⟩ ⟨14853, 403, 13122, 8047, 3129⟩ ⟨1218, 15936, 5043, 10221, 13947⟩ ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ ⟨13702, 15235, 9479, 8652, 1643⟩ ⟨10901, 10489, 8066, 8778, 7570⟩
private def t3V3_fQ5 : ModSer5 := ⟨1056, 4678, 12375, 4181, 7963⟩
private def t3V3_fP05 : ModSer5 := ⟨6149, 6392, 11160, 14096, 11017⟩
private def t3V3_B3 : Fin 3 → Disk11 := ![.P3, .P5, .V1]
private def t3V3_m4 : Fin 3 → ℕ := ![1532, 1123, 1428]
private def t3V3_s5 : Fin 3 → ModSer5 := ![⟨0, 5230, 3864, 16407, 7572⟩, ⟨0, 4762, 12597, 6582, 5180⟩, ⟨0, 1475, 7912, 11931, 9140⟩]
private def t3V3_mon (m : Stage2.ReducedMon 3) : Fin 4 → ModSer5 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨8777, 4891, 4342, 14029, 16204⟩, ⟨6517, 11264, 7028, 3992, 12823⟩, ⟨10061, 5242, 2676, 16217, 12250⟩, ⟨8046, 10793, 11458, 1200, 10794⟩]
  | 2, 1, 0 => ![⟨15997, 6867, 1402, 12005, 8202⟩, ⟨4290, 4303, 4170, 5589, 14348⟩, ⟨1325, 2598, 269, 16781, 10241⟩, ⟨13211, 7290, 8297, 267, 8891⟩]
  | 2, 0, 1 => ![⟨10274, 1702, 12698, 11791, 15473⟩, ⟨996, 3705, 2374, 557, 1228⟩, ⟨1324, 6149, 7301, 1639, 15347⟩, ⟨2694, 4772, 11651, 2846, 8064⟩]
  | 1, 2, 0 => ![⟨6215, 2520, 2714, 5250, 9828⟩, ⟨7024, 9941, 248, 1028, 13269⟩, ⟨11505, 596, 1040, 274, 14534⟩, ⟨3543, 9650, 1380, 14850, 9544⟩]
  | 1, 1, 1 => ![⟨11083, 5324, 10304, 5423, 5889⟩, ⟨3415, 11384, 10943, 8567, 7576⟩, ⟨6073, 10579, 7782, 9163, 10642⟩, ⟨3544, 13307, 3822, 7398, 3784⟩]
  | 1, 0, 2 => ![⟨15658, 14019, 10517, 7647, 11703⟩, ⟨9599, 2824, 13047, 12375, 11163⟩, ⟨12775, 6042, 5532, 14576, 5355⟩, ⟨2789, 3293, 5142, 12930, 13433⟩]
  | 0, 3, 0 => ![⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩]
  | 0, 2, 1 => ![⟨10592, 14287, 14093, 11557, 6979⟩, ⟨9783, 6866, 16559, 15779, 3538⟩, ⟨5303, 16211, 15767, 16533, 2273⟩, ⟨13263, 7157, 15427, 1957, 7263⟩]
  | 0, 1, 2 => ![⟨12258, 16099, 11604, 10763, 13634⟩, ⟨5688, 6543, 7558, 10891, 4114⟩, ⟨3334, 9858, 974, 15314, 2089⟩, ⟨13316, 16517, 866, 1744, 348⟩]
  | 0, 0, 3 => ![⟨14270, 15174, 10048, 11692, 3110⟩, ⟨12116, 2763, 13937, 7633, 425⟩, ⟨14873, 8606, 9246, 2366, 9679⟩, ⟨9118, 15433, 5391, 1893, 8750⟩]
  | _, _, _ => 0
private lemma t3V3_hmon_0 (m : Stage2.ReducedMon 3) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3V3_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3V3_va5
    quotMul t3V3_pw5 (quotMul t3V3_pw5 (quotPow t3V3_pw5 xQ5 m.1.1) (quotPow t3V3_pw5 yQ5 m.1.2.1))
      (quotPow t3V3_pw5 t3V3_va5 m.1.2.2) 0 = t3V3_mon m 0 := by
  dsimp only; revert m; decide +kernel
private lemma t3V3_hmon_1 (m : Stage2.ReducedMon 3) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3V3_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3V3_va5
    quotMul t3V3_pw5 (quotMul t3V3_pw5 (quotPow t3V3_pw5 xQ5 m.1.1) (quotPow t3V3_pw5 yQ5 m.1.2.1))
      (quotPow t3V3_pw5 t3V3_va5 m.1.2.2) 1 = t3V3_mon m 1 := by
  dsimp only; revert m; decide +kernel
private lemma t3V3_hmon_2 (m : Stage2.ReducedMon 3) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3V3_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3V3_va5
    quotMul t3V3_pw5 (quotMul t3V3_pw5 (quotPow t3V3_pw5 xQ5 m.1.1) (quotPow t3V3_pw5 yQ5 m.1.2.1))
      (quotPow t3V3_pw5 t3V3_va5 m.1.2.2) 2 = t3V3_mon m 2 := by
  dsimp only; revert m; decide +kernel
private lemma t3V3_hmon_3 (m : Stage2.ReducedMon 3) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3V3_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3V3_va5
    quotMul t3V3_pw5 (quotMul t3V3_pw5 (quotPow t3V3_pw5 xQ5 m.1.1) (quotPow t3V3_pw5 yQ5 m.1.2.1))
      (quotPow t3V3_pw5 t3V3_va5 m.1.2.2) 3 = t3V3_mon m 3 := by
  dsimp only; revert m; decide +kernel
private lemma t3V3_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ5 : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3V3_va5
    let yQ5 : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3V3_va5
    quotMul t3V3_pw5 (quotMul t3V3_pw5 (quotPow t3V3_pw5 xQ5 m.1.1) (quotPow t3V3_pw5 yQ5 m.1.2.1))
      (quotPow t3V3_pw5 t3V3_va5 m.1.2.2) i = t3V3_mon m i := by
  fin_cases i
  · exact t3V3_hmon_0 m
  · exact t3V3_hmon_1 m
  · exact t3V3_hmon_2 m
  · exact t3V3_hmon_3 m
private lemma t3V3_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3V3_e0) ∈
    Stage2.homSpace 3 (([3].map (RLineF ℚ_[7])).sum + ([(.P1, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_vac [3] (by decide) [(.P1, 2)] (by decide) t3V3_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 t3V3_e0 1 (by decide) (mkV3 (-1) 0 1 0 0 0 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P1_k 2 (by omega) t3V3_e0 hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)))
private lemma t3V3_hb_R (s : Fin 4) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3V3_b s)) ∈
    Stage2.homSpace 3 (([3].map (RLineF ℚ_[7])).sum + ([(.P1, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_vac [3] (by decide) [(.P1, 2)] (by decide) (t3V3_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t3V3_b 0) 1 (by decide) (mkV3 0 (-1) 0 0 1 0 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P1_k 2 (by omega) (t3V3_b 0) hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)))
  · exact mem_homSpace_vac [3] (by decide) [(.P1, 2)] (by decide) (t3V3_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t3V3_b 1) 1 (by decide) (mkV3 (-1) (-1) (-1) 0 1 2 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P1_k 2 (by omega) (t3V3_b 1) hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)))
  · exact mem_homSpace_vac [3] (by decide) [(.P1, 2)] (by decide) (t3V3_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t3V3_b 2) 1 (by decide) (mkV3 (-1) (-5) (-9) (-8) 5 6 0 0 (-8) 4) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P1_k 2 (by omega) (t3V3_b 2) hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)))
  · exact mem_homSpace_vac [3] (by decide) [(.P1, 2)] (by decide) (t3V3_b 3) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t3V3_b 3) 1 (by decide) (mkV3 (-1) (-3) (-5) (-4) 3 2 0 0 (-4) 4) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P1_k 2 (by omega) (t3V3_b 3) hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)))
private theorem t3V3_decomp (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2)) :
    ∃ (fQm fP0m : ℤ_[7]) (mB : Fin 3 → ℤ_[7]),
      PadicInt.toZMod fQm ≠ 0 ∧ PadicInt.toZMod fP0m ≠ 0 ∧
      PadicInt.toZModPow 5 fQm = evalModSer5AtSevenMul t3V3_fQ5 (PadicInt.toZModPow 5 m) ∧
      PadicInt.toZModPow 5 fP0m = evalModSer5AtSevenMul t3V3_fP05 (PadicInt.toZModPow 5 m) ∧
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3V3_m4 j) (t3V3_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .V3 m).1.support (subD0Q7 4 E hE.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .V3 m) (subD0Q7 4 E hE.deg) =
        log7 (((fQm : ℚ_[7]) / (((diskParam .V3 m).1 : ℚ_[7]) + (diskParam .V3 m).2.1 + (diskParam .V3 m).2.2) ^ 3) / (fP0m : ℚ_[7])) +
        (([3].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .V3 m) baseOffsetQ7 +
        ([3].map (fun l => h7LocQ7 (ptDiv0Q7 .V3 m) (rlineWDiv l))).sum -
        ([(.P1, 2)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 (t3V3_B3 j)) +
          h7LocQ7 (ptDiv0Q7 .V3 m) ⟨tinyDiv [(t3V3_B3 j, mB j, 0)], degDiv_tinyDiv _⟩) := by
  rcases toModSer5_t3PwQv .V3 0 t3V3_g5 t3V3_invD5 (by decide +kernel) (by intro k; fin_cases k <;> decide +kernel) t3V3_pw5 t3V3_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hPw, hQv⟩
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t3_chow_poly_spec .V3 0 m; ⟨P, hP⟩
  refine moving_chow_cubic_cert (by omega) (by omega) .V3 0 (t3PwPS .V3 0) (t3QvPS .V3 0) t3V3_pw5 t3V3_qv5 t3V3_invDisc5 t3V3_va5
    hPw hQv (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) [3] [(.P1, 2)] t3V3_B3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) t3V3_e0 t3V3_b t3V3_he0_R t3V3_hb_R
    t3V3_M5 t3V3_rhs5 t3V3_beta5 t3V3_fA5
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3V3_mon t3V3_hmon]; fin_cases i <;> fin_cases j <;> decide +kernel)
    (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3V3_mon t3V3_hmon]; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t3V3_M5 t3V3_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel)) (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel) t3V3_fQ5 t3V3_fP05
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) t3V3_m4 t3V3_s5
    (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [3] [(.P1, 2)] (t3V3_B3 j) m' (by fin_cases j <;> decide))
    m E _ _ hE (t3_chow_poly_spec .V3 0 m) ?_ ?_
  · refine disjoint_R_eff_E [3] [(.P1, 2)] E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      exact (hE.disjoint_RLineF3_of_chowW_ne_zero hpoly (qcT3ChowW_poly_b _ _ _) (qcT3ChowW_homog _ _ _)
        (by simpa using t3ChowW_ne_zero_of_mod7 .V3 m 1 0 (-3) (by decide +kernel))).symm
    · intro bk hbk
      rcases List.mem_singleton.mp hbk with rfl
      exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V3 .P1 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P3 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V3 .P3 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V3 .P5 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V1 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .V3 .V1 m m' 0 (by decide +kernel))

/-! ### Moving Tangent Cubic `tanV3` (`fix = [('P1', 1), ('P2', 2), ('P4', 1), ('P5', 2), ('P6', 1)]`, `B3 = ['V0', 'V1', 'V2']`) -/
private def tanV3_e0 : Stage2.V 3 ℤ := mkV3 (-3) 11 1 (-8) (-11) 5 0 5 0 0
private def tanV3_b : Fin 2 → Stage2.V 3 ℤ := ![mkV3 8 (-11) (-11) 3 6 0 0 0 5 0, mkV3 (-13) 16 26 (-3) (-16) (-15) 0 0 0 5]
private def tanV3_M5 : Matrix (Fin 2) (Fin 2) ModSer5 := ![![⟨1074, 5264, 7982, 7854, 5630⟩, ⟨8452, 13296, 5826, 11186, 180⟩], ![⟨5264, 15964, 6755, 5713, 12565⟩, ⟨13296, 11652, 16751, 720, 15596⟩]]
private def tanV3_rhs5 : Fin 2 → ModSer5 := ![⟨10314, 12849, 13364, 2048, 13263⟩, ⟨12849, 9921, 6144, 2631, 13420⟩]
private def tanV3_beta5 : Fin 2 → ModSer5 := ![⟨16571, 2733, 15261, 1186, 3777⟩, ⟨15315, 13465, 5450, 300, 14677⟩]
private def tanV3_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨698, 14889, 817, 5588, 7485⟩ ⟨12349, 500, 3364, 8561, 8408⟩ ⟨14226, 694, 7443, 11561, 3915⟩ ⟨3760, 1418, 12626, 2658, 914⟩ ⟨5638, 2642, 4366, 2316, 6321⟩ ⟨5578, 16516, 2285, 12307, 15143⟩ ⟨0, 0, 0, 0, 0⟩ ⟨5, 0, 0, 0, 0⟩ ⟨15627, 13665, 9077, 5930, 2078⟩ ⟨9347, 97, 10443, 1500, 6157⟩
private def tanV3_fP05 : ModSer5 := ⟨698, 14889, 817, 5588, 7485⟩
private def tanV3_c2_5 : ModSer5 := ⟨15709, 3999, 10054, 8544, 8126⟩
private def tanV3_B3 : Fin 3 → Disk11 := ![.V0, .V1, .V2]
private def tanV3_m4 : Fin 3 → ℕ := ![1667, 886, 997]
private def tanV3_s5 : Fin 3 → ModSer5 := ![⟨0, 3859, 10005, 9881, 7258⟩, ⟨0, 14450, 6866, 5157, 7584⟩, ⟨0, 3944, 6840, 16651, 14014⟩]
private def v3_f4_5 : ModSer5 := ⟨1060, 8976, 2440, 16744, 4231⟩
private def v3_l0_5 : ModSer5 := ⟨11152, 14744, 2555, 5766, 1081⟩
private def v3_dz_5 : ModSer5 := ⟨9804, 10243, 11205, 10297, 9548⟩
private def v3_psi1N_rest5 : ModSer5 := ⟨8210, 182, 2118, 11951, 13544⟩
private def v3_psi1D_rest5 : ModSer5 := ⟨14296, 13297, 4359, 6887, 7708⟩
private def v3_dz2_5 : ModSer5 := ⟨15990, 1094, 16291, 13516, 7431⟩
private def v3_psi2N5 : ModSer5 := ⟨9808, 9056, 12131, 7230, 7933⟩
private def v3_psi2D5 : ModSer5 := ⟨16698, 14753, 9686, 11179, 9752⟩
private def v3_L1_5 : ModSer5 := ⟨14927, 16120, 6454, 1922, 11565⟩
private lemma tanV3_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) tanV3_e0) ∈
    Stage2.homSpace 3 ((([] : List (Fin 4)).map (RLineF ℚ_[7])).sum +
      (([(.P1, (1 : ℤ)), (.P2, 2), (.P4, 1), (.P5, 2), (.P6, 1)] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_vac [] (by decide) [(.P1, 1), (.P2, 2), (.P4, 1), (.P5, 2), (.P6, 1)] (by decide) tanV3_e0 (fun l hl => by simp at hl) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P1 0 1 0 1 (by simpa using rat_coords_P1) tanV3_e0 hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_P2_k 2 (by omega) tanV3_e0 hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) tanV3_e0 hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_P5_k2_int tanV3_e0 hfQ (by decide) (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) tanV3_e0 hfQ (by decide))
private lemma tanV3_hb_R (s : Fin 2) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (tanV3_b s)) ∈
    Stage2.homSpace 3 ((([] : List (Fin 4)).map (RLineF ℚ_[7])).sum +
      (([(.P1, (1 : ℤ)), (.P2, 2), (.P4, 1), (.P5, 2), (.P6, 1)] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_vac [] (by decide) [(.P1, 1), (.P2, 2), (.P4, 1), (.P5, 2), (.P6, 1)] (by decide) (tanV3_b 0) (fun l hl => by simp at hl) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P1 0 1 0 1 (by simpa using rat_coords_P1) (tanV3_b 0) hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_P2_k 2 (by omega) (tanV3_b 0) hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (tanV3_b 0) hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_P5_k2_int (tanV3_b 0) hfQ (by decide) (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) (tanV3_b 0) hfQ (by decide))
  · exact mem_homSpace_vac [] (by decide) [(.P1, 1), (.P2, 2), (.P4, 1), (.P5, 2), (.P6, 1)] (by decide) (tanV3_b 1) (fun l hl => by simp at hl) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P1 0 1 0 1 (by simpa using rat_coords_P1) (tanV3_b 1) hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_P2_k 2 (by omega) (tanV3_b 1) hfQ (fun _ => by decide) (fun _ => by decide) (fun h => absurd h (by omega)); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) (tanV3_b 1) hfQ (by decide); rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_P5_k2_int (tanV3_b 1) hfQ (by decide) (by decide); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) (tanV3_b 1) hfQ (by decide))

private def v3Base49 (B : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (h7BaseDiv0BaseAlt5 B .V3) + h7TinyBaseAlt49 B .V3 y

private def v3Tiny49 (B : Disk11) (yB : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  h7TinyBaseAlt49 .V3 B yB - h7TinyBaseAlt49 .P0 B yB

private def v3Eval49 (s : ModSer5) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 s.c0 + 7 * mod5To49 s.c1 * y

private def v3H1_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  let mT2_0 := henselM49 (t2V3_m4 0) (t2V3_s5 0) y
  let mT2_1 := henselM49 (t2V3_m4 1) (t2V3_s5 1) y
  let mT2_2 := henselM49 (t2V3_m4 2) (t2V3_s5 2) y
  let hOff := mod5To49 (h7BaseDiv0BaseOffset5 .V3) + h7TinyBaseOffset49 .V3 y
  let hW1 := mod5To49 (baseHeightW5 .V3 1) + h7TinyW49 1 .V3 y
  let hT2 := log7Mod49 (v3Eval49 t2V3_fQ5 y * ((v3Eval49 v3_L1_5 y) ^ 3 * v3Eval49 t2V3_fP05 y)⁻¹) +
    (-2 : ZMod (7 ^ 2)) * hOff + hW1 - (v3Base49 .P1 y + v3Base49 .P4 y + v3Base49 .P5 y) -
    ((v3Base49 .P2 y + v3Tiny49 .P2 mT2_0) + (v3Base49 .P3 y + v3Tiny49 .P3 mT2_1) + (v3Base49 .V2 y + v3Tiny49 .V2 mT2_2))
  let mt0 := henselM49 (tanV3_m4 0) (tanV3_s5 0) y
  let mt1 := henselM49 (tanV3_m4 1) (tanV3_s5 1) y
  let mt2 := henselM49 (tanV3_m4 2) (tanV3_s5 2) y
  let hTan_noLog := 2 * hOff + (v3Base49 .P1 y + 2 * v3Base49 .P2 y + v3Base49 .P4 y + 2 * v3Base49 .P5 y + v3Base49 .P6 y) +
    ((v3Base49 .V0 y + v3Tiny49 .V0 mt0) + (v3Base49 .V1 y + v3Tiny49 .V1 mt1) + (v3Base49 .V2 y + v3Tiny49 .V2 mt2))
  let logN := v3Eval49 v3_psi1N_rest5 y * v3Eval49 tanV3_fP05 y
  let logD := v3Eval49 v3_psi1D_rest5 y * v3Eval49 v3_dz2_5 y * v3Eval49 tanV3_c2_5 y;
  -(3 * hT2 - hTan_noLog + 3 * v3Base49 .P1 y + 3 * v3Base49 .P4 y) + log7Mod49 (logN * logD⁻¹) - globalQ1Disk49 .V3 y

private def v3H2_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  let mT2_0 := henselM49 (t2V3_m4 0) (t2V3_s5 0) y
  let mT2_1 := henselM49 (t2V3_m4 1) (t2V3_s5 1) y
  let mT2_2 := henselM49 (t2V3_m4 2) (t2V3_s5 2) y
  let mT3_0 := henselM49 (t3V3_m4 0) (t3V3_s5 0) y
  let mT3_1 := henselM49 (t3V3_m4 1) (t3V3_s5 1) y
  let mT3_2 := henselM49 (t3V3_m4 2) (t3V3_s5 2) y
  let hOff := mod5To49 (h7BaseDiv0BaseOffset5 .V3) + h7TinyBaseOffset49 .V3 y
  let hW1 := mod5To49 (baseHeightW5 .V3 1) + h7TinyW49 1 .V3 y
  let hW2 := mod5To49 (baseHeightW5 .V3 2) + h7TinyW49 2 .V3 y
  let hT2 := log7Mod49 (v3Eval49 t2V3_fQ5 y * ((v3Eval49 v3_L1_5 y) ^ 3 * v3Eval49 t2V3_fP05 y)⁻¹) +
    (-2 : ZMod (7 ^ 2)) * hOff + hW1 - (v3Base49 .P1 y + v3Base49 .P4 y + v3Base49 .P5 y) -
    ((v3Base49 .P2 y + v3Tiny49 .P2 mT2_0) + (v3Base49 .P3 y + v3Tiny49 .P3 mT2_1) + (v3Base49 .V2 y + v3Tiny49 .V2 mT2_2))
  let hT3 := log7Mod49 (v3Eval49 t3V3_fQ5 y * ((v3Eval49 v3_L1_5 y) ^ 3 * v3Eval49 t3V3_fP05 y)⁻¹) +
    (-2 : ZMod (7 ^ 2)) * hOff + hW2 - 2 * v3Base49 .P1 y -
    ((v3Base49 .P3 y + v3Tiny49 .P3 mT3_0) + (v3Base49 .P5 y + v3Tiny49 .P5 mT3_1) + (v3Base49 .V1 y + v3Tiny49 .V1 mT3_2));
  -(hT3 - hT2 - v3Base49 .P1 y + 2 * v3Base49 .P2 y - 2 * v3Base49 .P4 y) +
    log7Mod49 (v3Eval49 v3_psi2N5 y * (v3Eval49 v3_psi2D5 y)⁻¹) - globalQ2Disk49 .V3 y

private lemma v3_no_root_mod49 : ∀ y : ZMod (7 ^ 2), v3H1_49 y ≠ 0 ∨ v3H2_49 y ≠ 0 := by decide +kernel

private lemma v3_T2_49_eq (m : ℤ_[7]) (y : ZMod (7 ^ 2)) (hy : mod5To49 (PadicInt.toZModPow 5 m) = y)
    (T2_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2)) :
    Disjoint (ptDiv0Q7 .V3 m).1.support (subD0Q7 3 T2_div hT2.deg).1.support ∧
    mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V3 m) (subD0Q7 3 T2_div hT2.deg))) =
      log7Mod49 (v3Eval49 t2V3_fQ5 y * ((v3Eval49 v3_L1_5 y) ^ 3 * v3Eval49 t2V3_fP05 y)⁻¹) +
      (-2 : ZMod (7 ^ 2)) * (mod5To49 (h7BaseDiv0BaseOffset5 .V3) + h7TinyBaseOffset49 .V3 y) +
      (mod5To49 (baseHeightW5 .V3 1) + h7TinyW49 1 .V3 y) - (v3Base49 .P1 y + v3Base49 .P4 y + v3Base49 .P5 y) -
      ((v3Base49 .P2 y + v3Tiny49 .P2 (henselM49 (t2V3_m4 0) (t2V3_s5 0) y)) +
       (v3Base49 .P3 y + v3Tiny49 .P3 (henselM49 (t2V3_m4 1) (t2V3_s5 1) y)) +
       (v3Base49 .V2 y + v3Tiny49 .V2 (henselM49 (t2V3_m4 2) (t2V3_s5 2) y))) := by
  rcases t2V3_decomp m T2_div hT2 with ⟨f2Q, f2P0, mT2, hf2Q_u, hf2P0_u, hf2Q5, hf2P05, hmT2_4, hd_T2, hv_T2⟩
  refine ⟨hd_T2, ?_⟩
  rcases toModSer5_coords .V3 with ⟨hxV3, hyV3, hzV3⟩
  have hL1_ms5 : toModSer5 ((diskSpec .V3).xPS + (diskSpec .V3).yPS + (diskSpec .V3).zPS) = v3_L1_5 := by
    simp only [map_add, hxV3, hyV3, hzV3]; decide +kernel
  have hbase49 : ∀ (B : Disk11) (hBV : .V3 ≠ B) (hB0 : B ≠ .P0),
      mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 B))) = v3Base49 B y := fun B hBV hB0 => by
    rw [toZModPow5_h7LocQ7_ptDiv0_baseAlt .V3 B hBV hB0 m, map_add, mod5To49_h7TinyBaseAlt5, hy]; rfl
  let l1m : ℤ_[7] := (diskParam .V3 m).1 + (diskParam .V3 m).2.1 + (diskParam .V3 m).2.2
  have hl1m_eq : l1m = evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec .V3).xPS + (diskSpec .V3).yPS + (diskSpec .V3).zPS) := by
    simp only [l1m, map_add]; rfl
  have hl1m_u : PadicInt.toZMod l1m ≠ 0 := by rw [hl1m_eq, toZMod_evalPS_of_ms5 hL1_ms5 m]; decide
  have hev49_of5 : ∀ (a : ℤ_[7]) (s : ModSer5), PadicInt.toZModPow 5 a = evalModSer5AtSevenMul s (PadicInt.toZModPow 5 m) →
      mod5To49 (PadicInt.toZModPow 5 a) = v3Eval49 s y := fun a s ha => by
    rw [ha]; unfold evalModSer5AtSevenMul v3Eval49; simp only [map_add, map_mul, map_pow, map_ofNat, hy]
    have h72 : (7 : ZMod (7 ^ 2)) ^ 2 = 0 := by decide
    have h73 : (7 : ZMod (7 ^ 2)) ^ 3 = 0 := by decide
    have h74 : (7 : ZMod (7 ^ 2)) ^ 4 = 0 := by decide
    rw [mul_pow, mul_pow, mul_pow, h72, h73, h74]; ring
  have hlog_eq : ((f2Q : ℚ_[7]) / (((diskParam .V3 m).1 : ℚ_[7]) + (diskParam .V3 m).2.1 + (diskParam .V3 m).2.2) ^ 3) / (f2P0 : ℚ_[7]) =
      (f2Q : ℚ_[7]) / ((l1m ^ 3 * f2P0 : ℤ_[7]) : ℚ_[7]) := by
    have h1' : (((diskParam .V3 m).1 : ℚ_[7]) + (diskParam .V3 m).2.1 + (diskParam .V3 m).2.2) = (l1m : ℚ_[7]) := by simp [l1m]
    rw [h1', PadicInt.coe_mul, PadicInt.coe_pow, div_div]
  have hden_u : PadicInt.toZMod (l1m ^ 3 * f2P0) ≠ 0 := by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 3 hl1m_u) hf2P0_u
  have hT2_log49 : mod5To49 (PadicInt.toZModPow 5 (log7 ((f2Q : ℚ_[7]) / ((l1m ^ 3 * f2P0 : ℤ_[7]) : ℚ_[7])))) =
      log7Mod49 (v3Eval49 t2V3_fQ5 y * ((v3Eval49 v3_L1_5 y) ^ 3 * v3Eval49 t2V3_fP05 y)⁻¹) := by
    rw [mod5To49_log7_div_Z7 _ _ hf2Q_u hden_u, map_mul, map_mul, map_pow, map_pow, hl1m_eq,
      mod5To49_evalPS_seven_mul _ _ hL1_ms5 m, hev49_of5 f2Q t2V3_fQ5 hf2Q5, hev49_of5 f2P0 t2V3_fP05 hf2P05, hy]; rfl
  rw [hv_T2, hlog_eq, Fin.sum_univ_three]
  simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.cast_one, Int.cast_one, one_mul, rlineWDiv_two, t2V3_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    map_sub, map_add, map_mul, map_one, map_ofNat, hT2_log49,
    toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To49_h7TinyBaseOffset5,
    toZModPow5_h7LocQ7_ptDiv0_WBasis, mod5To49_h7TinyW5,
    hbase49 .P1 (by decide) (by decide), hbase49 .P4 (by decide) (by decide), hbase49 .P5 (by decide) (by decide),
    hbase49 .P2 (by decide) (by decide), hbase49 .P3 (by decide) (by decide), hbase49 .V2 (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V3 .P2 (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V3 .P3 (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V3 .V2 (by decide) (by decide),
    mod5To49_eq_henselM49 (hmT2_4 0), mod5To49_eq_henselM49 (hmT2_4 1), mod5To49_eq_henselM49 (hmT2_4 2), hy]
  unfold v3Tiny49; ring

private lemma v3_tan_bundle (m : ℤ_[7])
    (hHess : qcHessPrim (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2 ≠ 0) :
    let p := diskParam .V3 m
    ∃ (c2m fTanP0m : ℤ_[7]) (mt : Fin 3 → ℤ_[7]),
      PadicInt.toZMod c2m ≠ 0 ∧ PadicInt.toZMod fTanP0m ≠ 0 ∧
      mod5To49 (PadicInt.toZModPow 5 c2m) = v3Eval49 tanV3_c2_5 (mod5To49 (PadicInt.toZModPow 5 m)) ∧
      mod5To49 (PadicInt.toZModPow 5 fTanP0m) = v3Eval49 tanV3_fP05 (mod5To49 (PadicInt.toZModPow 5 m)) ∧
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mt j)) = mod5To4 (henselM5 (tanV3_m4 j) (tanV3_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .V3 m).1.support (subD0Q7 2 (tanResDivQ7 .V3 m) (degDiv_tanResDivQ7 .V3 m)).1.support ∧
      h7LocQ7 (ptDiv0Q7 .V3 m) (subD0Q7 2 (tanResDivQ7 .V3 m) (degDiv_tanResDivQ7 .V3 m)) =
        log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 /
          (((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 * (c2m : ℚ_[7]))) /
          (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (fTanP0m : ℚ_[7]))) +
        2 * h7LocQ7 (ptDiv0Q7 .V3 m) baseOffsetQ7 +
        (([(.P1, (1 : ℤ)), (.P2, 2), (.P4, 1), (.P5, 2), (.P6, 1)] : List (Disk11 × ℤ)).map
          (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 bk.1))).sum +
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 (tanV3_B3 j)) +
          h7LocQ7 (ptDiv0Q7 .V3 m) ⟨tinyDiv [(tanV3_B3 j, mt j, 0)], degDiv_tinyDiv _⟩) := by
  intro p
  rcases toModSer5_coords .V3 with ⟨hxV3, hyV3, hzV3⟩
  let e0 := Stage2.mapV 3 (Int.castRingHom ℤ_[7]) tanV3_e0
  let b : Fin 2 → Stage2.V 3 ℤ_[7] := fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (tanV3_b s)
  have h95 : ∀ f : PowerSeries ℤ_[7], toModSer5 f = modSer9To5 (toModSerN 9 f) := fun _ => rfl
  let rhs : Fin 2 → PowerSeries ℤ_[7] := fun i => match i with | 0 => -evalV_PS 3 e0 .V3 | 1 => -derivPS (evalV_PS 3 e0 .V3)
  have hM_eq : ∀ i j, toModSer5 (tanEvalMat .V3 b i j) = tanV3_M5 i j := fun i j => by
    fin_cases i <;> fin_cases j
    · change toModSer5 (evalV_PS 3 (b 0) .V3) = _; rw [h95, toModSerN9_evalV_PS_int]; decide +kernel
    · change toModSer5 (evalV_PS 3 (b 1) .V3) = _; rw [h95, toModSerN9_evalV_PS_int]; decide +kernel
    · change toModSer5 (derivPS (evalV_PS 3 (b 0) .V3)) = _; rw [toModSer5_derivPS _ _ (toModSerN9_evalV_PS_int _ .V3)]; decide +kernel
    · change toModSer5 (derivPS (evalV_PS 3 (b 1) .V3)) = _; rw [toModSer5_derivPS _ _ (toModSerN9_evalV_PS_int _ .V3)]; decide +kernel
  have hrhs_eq : ∀ i, toModSer5 (rhs i) = tanV3_rhs5 i := fun i => by
    fin_cases i
    · change toModSer5 (-evalV_PS 3 e0 .V3) = _; rw [map_neg, h95, toModSerN9_evalV_PS_int]; decide +kernel
    · change toModSer5 (-derivPS (evalV_PS 3 e0 .V3)) = _; rw [map_neg, toModSer5_derivPS _ _ (toModSerN9_evalV_PS_int _ .V3)]; decide +kernel
  rcases toModSer5_solveMatPS_of_mulVec (tanEvalMat .V3 b) rhs tanV3_M5 tanV3_rhs5 tanV3_beta5 hM_eq hrhs_eq
    (by decide +kernel) (by funext i; fin_cases i <;> decide +kernel) with ⟨hM_det, hbeta⟩
  let fTan := tanMovingF .V3 e0 b hM_det
  have hfTan_ms5 : ∀ e, toModSer5 (fTan e) = tanV3_fA5 e := fun e => by
    have h1 : (tanV3_e0 e : ModSer5) +
        ∑ s : Fin 2, tanV3_beta5 s * (tanV3_b s e : ModSer5) = tanV3_fA5 e := by
      revert e; decide +kernel
    rw [← h1]
    change toModSer5 ((Stage2.mapV 3 PowerSeries.C e0 + ∑ s : Fin 2, solveMatPS _ hM_det rhs s • Stage2.mapV 3 PowerSeries.C (b s)) e) = _
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul,
      Stage2.mapV, e0, b, eq_intCast, toModSer5_C_int, hbeta]
  have hP0_ms5 : toModSer5 (Stage2.evalV 3 fTan 1 0 0) = tanV3_fP05 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fTan = tanV3_fA5 from funext hfTan_ms5, map_one, map_zero]
    decide +kernel
  have hq0_mod7 : Stage2.mapV 3 PadicInt.toZMod (Stage2.mapV 3 PowerSeries.constantCoeff fTan) ≠ 0 := by
    intro h0
    have h1' := congrArg (fun v => Stage2.evalV 3 v (1 : ZMod 7) 0 0) h0
    rw [Stage2.evalV_zero] at h1'
    have h2' : Stage2.evalV 3 (Stage2.mapV 3 PadicInt.toZMod (Stage2.mapV 3 PowerSeries.constantCoeff fTan)) 1 0 0 =
        mod5To7 tanV3_fP05.c0 := by
      rw [← toZMod_cc_of_ms5 hP0_ms5, Stage2.mapV_evalV, Stage2.mapV_evalV]; simp only [map_one, map_zero]
    rw [h2'] at h1'; exact (by decide : mod5To7 tanV3_fP05.c0 ≠ 0) h1'
  have hroots : ∀ j : Fin 3, ∃ (m0 : ℤ_[7])
      (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fTan) (tanV3_B3 j)) = 0)
      (h1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fTan) (tanV3_B3 j)))) ≠ 0),
      PadicInt.toZModPow 4 m0 = (tanV3_m4 j : ZMod (7 ^ 4)) ∧
      toModSer5 (henselRootPSFrom 3 fTan (tanV3_B3 j) m0 h0 h1) = tanV3_s5 j ∧
      ∀ mm : ℤ_[7], mod5To4 (PadicInt.toZModPow 5 (m0 + mm * evalPS (7 * mm) (dvd_mul_right 7 mm)
        (henselRootPSFromTilde 3 fTan (tanV3_B3 j) m0 h0 h1))) =
        mod5To4 (henselM5 (tanV3_m4 j) (tanV3_s5 j) (PadicInt.toZModPow 5 mm)) := fun j =>
    certify_hensel_root fTan tanV3_fA5 hfTan_ms5 (tanV3_B3 j) (tanV3_m4 j) (tanV3_s5 j)
      (by fin_cases j <;> rfl) (by fin_cases j <;> decide +kernel) (by fin_cases j <;> decide +kernel)
      (by fin_cases j <;> decide +kernel) (by fin_cases j <;> decide +kernel)
  choose m0_t h0_t h1_t _ _ hmt_4 using hroots
  let fix_t : List (Disk11 × ℤ) := [(.P1, 1), (.P2, 2), (.P4, 1), (.P5, 2), (.P6, 1)]
  let R_eff : Stage2.Div ℚ_[7] := (fix_t.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum
  have hR_deg : Stage2.degDiv R_eff = 7 := by
    simp [R_eff, fix_t, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
  have he0_R' : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) e0 ∈ Stage2.homSpace 3 R_eff := by
    simpa [R_eff, fix_t, e0] using tanV3_he0_R
  have hb_R' : ∀ s : Fin 2, Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (b s) ∈ Stage2.homSpace 3 R_eff := fun s => by
    simpa [R_eff, fix_t, b] using tanV3_hb_R s
  rcases tanCubic_moving_v3 .V3 R_eff hR_deg e0 b he0_R' hb_R' hM_det tanV3_B3 (by decide) (by decide)
    m0_t hq0_mod7 h0_t h1_t
    (fun m' => by simpa [R_eff, fix_t] using notMem_R_eff_pt [] fix_t .V3 m' (by decide))
    (fun j m' => by simpa [R_eff, fix_t] using notMem_R_eff_pt [] fix_t (tanV3_B3 j) m' (by fin_cases j <;> decide)) m with
    ⟨hfTmQ, hc0, hc1, hdiv_t⟩
  let fTm := Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) fTan
  let mt : Fin 3 → ℤ_[7] := fun j => m0_t j + m * evalPS (7 * m) (dvd_mul_right 7 m)
    (henselRootPSFromTilde 3 fTan (tanV3_B3 j) (m0_t j) (h0_t j) (h1_t j))
  let c2PS : PowerSeries ℤ_[7] := coeff2ShiftPS (evalV_PS 3 e0 .V3) +
    solveMatPS (tanEvalMat .V3 b) hM_det rhs 0 * coeff2ShiftPS (evalV_PS 3 (b 0) .V3) +
    solveMatPS (tanEvalMat .V3 b) hM_det rhs 1 * coeff2ShiftPS (evalV_PS 3 (b 1) .V3)
  have hc2_ms5 : toModSer5 c2PS = tanV3_c2_5 := by
    dsimp only [c2PS]
    rw [map_add, map_add, map_mul, map_mul, hbeta 0, hbeta 1,
      toModSer5_coeff2ShiftPS _ _ (toModSerN9_evalV_PS_int tanV3_e0 .V3),
      toModSer5_coeff2ShiftPS _ _ (toModSerN9_evalV_PS_int (tanV3_b 0) .V3),
      toModSer5_coeff2ShiftPS _ _ (toModSerN9_evalV_PS_int (tanV3_b 1) .V3)]
    decide +kernel
  have hc2_eq : PowerSeries.coeff 2 (shiftPS m (evalV_PS 3 fTm .V3)) = evalPS (7 * m) (dvd_mul_right 7 m) c2PS := by
    have hfTm_eq : fTm = e0 + evalPS (7 * m) (dvd_mul_right 7 m) (solveMatPS (tanEvalMat .V3 b) hM_det rhs 0) • b 0 +
        evalPS (7 * m) (dvd_mul_right 7 m) (solveMatPS (tanEvalMat .V3 b) hM_det rhs 1) • b 1 := by
      funext e
      change evalPS (7 * m) (dvd_mul_right 7 m) ((Stage2.mapV 3 PowerSeries.C e0 +
        ∑ s : Fin 2, solveMatPS (tanEvalMat .V3 b) hM_det rhs s • Stage2.mapV 3 PowerSeries.C (b s)) e) = _
      simp only [Pi.add_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Stage2.mapV, map_add, map_mul, evalPS_C]; ring
    have hev : evalV_PS 3 fTm .V3 = evalV_PS 3 e0 .V3 +
        PowerSeries.C (evalPS (7 * m) (dvd_mul_right 7 m) (solveMatPS (tanEvalMat .V3 b) hM_det rhs 0)) * evalV_PS 3 (b 0) .V3 +
        PowerSeries.C (evalPS (7 * m) (dvd_mul_right 7 m) (solveMatPS (tanEvalMat .V3 b) hM_det rhs 1)) * evalV_PS 3 (b 1) .V3 := by
      rw [hfTm_eq]; unfold evalV_PS; simp only [Stage2.mapV_add, Stage2.mapV_smul, Stage2.evalV_add, Stage2.evalV_smul]
    rw [hev, map_add (shiftPS m), map_add (shiftPS m), map_mul (shiftPS m), map_mul (shiftPS m),
      shiftPS_C, shiftPS_C, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      coeff_two_shiftPS_eq_evalPS, coeff_two_shiftPS_eq_evalPS, coeff_two_shiftPS_eq_evalPS]
    dsimp only [c2PS]; simp only [map_add, map_mul]
  have hDz_u : PadicInt.toZMod (qfDz p.1 p.2.1 p.2.2) ≠ 0 := by
    have h1' : qfDz p.1 p.2.1 p.2.2 = evalPS (7 * m) (dvd_mul_right 7 m) (qfDz (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) := by
      simp only [p, qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    rw [h1', toZMod_evalPS]; change PadicInt.toZMod (PowerSeries.constantCoeff _) ≠ 0
    have hms : toModSer5 (qfDz (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) =
        qfDz (diskX5 .V3) (diskY5 .V3) (diskZ5 .V3) := by
      simp only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV3, hyV3, hzV3]
    rw [toZMod_cc_of_ms5 hms]; decide +kernel
  have hDx_u : PadicInt.toZMod (qfDx p.1 p.2.1 p.2.2) ≠ 0 := by
    have h1' : qfDx p.1 p.2.1 p.2.2 = evalPS (7 * m) (dvd_mul_right 7 m) (qfDx (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) := by
      simp only [p, qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    rw [h1', toZMod_evalPS]; change PadicInt.toZMod (PowerSeries.constantCoeff _) ≠ 0
    have hms : toModSer5 (qfDx (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) =
        qfDx (diskX5 .V3) (diskY5 .V3) (diskZ5 .V3) := by
      simp only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV3, hyV3, hzV3]
    rw [toZMod_cc_of_ms5 hms]; decide +kernel
  let c2m : ℤ_[7] := evalPS (7 * m) (dvd_mul_right 7 m) c2PS
  have hc2_u : PadicInt.toZMod c2m ≠ 0 := by rw [toZMod_evalPS_of_ms5 hc2_ms5 m]; decide
  let fTanP0m : ℤ_[7] := evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fTan 1 0 0)
  have hfTanP0_eq : Stage2.evalV 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fTm) 1 0 0 = (fTanP0m : ℚ_[7]) := by
    have h := evalV_mapV_Q7_evalPS fTan m 1 0 0; simp only [PadicInt.coe_one, PadicInt.coe_zero] at h
    rw [show fTm = _ from rfl, h, evalV_evalPS_P0]
  have hfTanP0_u : PadicInt.toZMod fTanP0m ≠ 0 := by rw [toZMod_evalPS_of_ms5 hP0_ms5 m]; decide
  have hne_u : ∀ a : ℤ_[7], PadicInt.toZMod a ≠ 0 → (a : ℚ_[7]) ≠ 0 := fun a ha h0 => ha (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  have hHess_Q7 : ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => hHess (PadicInt.coe_eq_zero.mp h0)
  rcases h7LocQ7_ptDiv0_tanRes_tanCubic .V3 rfl m fTm hfTmQ fix_t tanV3_B3 mt (by decide) hdiv_t
    (by decide) (by decide) (by decide) (by decide) hc0 hc1
    (by rw [hc2_eq]; exact hne_u _ hc2_u) (hne_u _ hDz_u) hHess_Q7 (hne_u _ hDx_u)
    (by rw [hfTanP0_eq]; exact hne_u _ hfTanP0_u) with ⟨hd_tan, hv_tan⟩
  rw [hc2_eq, hfTanP0_eq] at hv_tan
  exact ⟨c2m, fTanP0m, mt, hc2_u, hfTanP0_u,
    by rw [mod5To49_evalPS_seven_mul _ _ hc2_ms5 m]; rfl,
    by rw [mod5To49_evalPS_seven_mul _ _ hP0_ms5 m]; rfl,
    fun j => hmt_4 j m, hd_tan, hv_tan⟩

private lemma v3_H1_zero (m : ℤ_[7]) (y : ZMod (7 ^ 2)) (hy : mod5To49 (PadicInt.toZModPow 5 m) = y)
    (T2_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2))
    (hHess : qcHessPrim (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2 ≠ 0)
    (h1 : qcH1 .V3 m T2_div hT2.deg = 0) : v3H1_49 y = 0 := by
  rcases v3_T2_49_eq m y hy T2_div hT2 with ⟨hd_T2, hT2_49⟩
  rcases v3_tan_bundle m hHess with ⟨c2m, fTanP0m, mt, hc2_u, hfTanP0_u, hc2_49, hfTanP0_49, hmt_4, hd_tan, hv_tan⟩
  rcases toModSer5_coords .V3 with ⟨hxV3, hyV3, hzV3⟩
  have hL1_ms5 : toModSer5 ((diskSpec .V3).xPS + (diskSpec .V3).yPS + (diskSpec .V3).zPS) = v3_L1_5 := by
    simp only [map_add, hxV3, hyV3, hzV3]; decide +kernel
  have hbase49 : ∀ (B : Disk11) (hBV : .V3 ≠ B) (hB0 : B ≠ .P0),
      mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 B))) = v3Base49 B y := fun B hBV hB0 => by
    rw [toZModPow5_h7LocQ7_ptDiv0_baseAlt .V3 B hBV hB0 m, map_add, mod5To49_h7TinyBaseAlt5, hy]; rfl
  let p := diskParam .V3 m
  let l1m : ℤ_[7] := p.1 + p.2.1 + p.2.2
  have hl1m_eq : l1m = evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec .V3).xPS + (diskSpec .V3).yPS + (diskSpec .V3).zPS) := by
    simp only [l1m, p, map_add]; rfl
  have hl1m_u : PadicInt.toZMod l1m ≠ 0 := by rw [hl1m_eq, toZMod_evalPS_of_ms5 hL1_ms5 m]; decide
  have hDz_u : PadicInt.toZMod (qfDz p.1 p.2.1 p.2.2) ≠ 0 := by
    have h1' : qfDz p.1 p.2.1 p.2.2 = evalPS (7 * m) (dvd_mul_right 7 m) (qfDz (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) := by
      simp only [p, qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    rw [h1', toZMod_evalPS]; change PadicInt.toZMod (PowerSeries.constantCoeff _) ≠ 0
    have hms : toModSer5 (qfDz (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) =
        qfDz (diskX5 .V3) (diskY5 .V3) (diskZ5 .V3) := by
      simp only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV3, hyV3, hzV3]
    rw [toZMod_cc_of_ms5 hms]; decide +kernel
  have hDx_u : PadicInt.toZMod (qfDx p.1 p.2.1 p.2.2) ≠ 0 := by
    have h1' : qfDx p.1 p.2.1 p.2.2 = evalPS (7 * m) (dvd_mul_right 7 m) (qfDx (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) := by
      simp only [p, qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    rw [h1', toZMod_evalPS]; change PadicInt.toZMod (PowerSeries.constantCoeff _) ≠ 0
    have hms : toModSer5 (qfDx (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) =
        qfDx (diskX5 .V3) (diskY5 .V3) (diskZ5 .V3) := by
      simp only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV3, hyV3, hzV3]
    rw [toZMod_cc_of_ms5 hms]; decide +kernel
  have hne_u : ∀ a : ℤ_[7], PadicInt.toZMod a ≠ 0 → (a : ℚ_[7]) ≠ 0 := fun a ha h0 => ha (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  have hHess_Q7 : ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => hHess (PadicInt.coe_eq_zero.mp h0)
  have h0 := congrArg (fun x => mod5To49 (PadicInt.toZModPow 5 x)) h1
  rw [map_zero, map_zero] at h0; rw [← h0]
  unfold qcH1
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .V3 .P1 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .V3 .P4 (by decide) (by decide) m
  have hd_3T2 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_T2
  have hd_a := disjoint_support_sub hd_3T2 hd_tan
  have hd_3P1 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P1
  have hd_3P4 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P4
  have hd_b := disjoint_support_add hd_a hd_3P1
  rw [Eclean1Q7_eq, h7LocQ7_add_right hd_b hd_3P4, h7LocQ7_add_right hd_a hd_3P1,
    h7LocQ7_sub_right hd_3T2 hd_tan, h7LocQ7_zsmul_right 3 hd_T2, h7LocQ7_zsmul_right 3 hd_P1,
    h7LocQ7_zsmul_right 3 hd_P4, hv_tan]
  let psi1Nr_PS : PowerSeries ℤ_[7] := (qcF4Prim (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) ^ 3 *
    (lineL0 (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) ^ 13
  let psi1Dr_PS : PowerSeries ℤ_[7] := (diskSpec .V3).zPS ^ 9 *
    (lineL1 (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) ^ 11
  let dz2_PS : PowerSeries ℤ_[7] := (qfDz (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) ^ 2
  have hf4_ms5 : toModSer5 (qcF4Prim (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) = v3_f4_5 := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV3, hyV3, hzV3]; decide +kernel
  have hl0_ms5 : toModSer5 (lineL0 (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) = v3_l0_5 := by
    simp only [lineL0, map_add, map_mul, map_ofNat, hyV3, hzV3]; decide +kernel
  have hdz_ms5 : toModSer5 (qfDz (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) = v3_dz_5 := by
    simp only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV3, hyV3, hzV3]; decide +kernel
  have hp1Nr_ms5 : toModSer5 psi1Nr_PS = v3_psi1N_rest5 := by
    dsimp only [psi1Nr_PS]; simp only [map_mul, map_pow, hf4_ms5, hl0_ms5]; decide +kernel
  have hp1Dr_ms5 : toModSer5 psi1Dr_PS = v3_psi1D_rest5 := by
    dsimp only [psi1Dr_PS]; simp only [lineL1, map_mul, map_pow, hzV3, hL1_ms5]; decide +kernel
  have hdz2_ms5 : toModSer5 dz2_PS = v3_dz2_5 := by
    dsimp only [dz2_PS]; simp only [map_pow, hdz_ms5]; decide +kernel
  let logNZ : ℤ_[7] := evalPS (7 * m) (dvd_mul_right 7 m) psi1Nr_PS * fTanP0m
  let logDZ : ℤ_[7] := evalPS (7 * m) (dvd_mul_right 7 m) psi1Dr_PS * evalPS (7 * m) (dvd_mul_right 7 m) dz2_PS * c2m
  have hlogN_u : PadicInt.toZMod logNZ ≠ 0 := by
    dsimp only [logNZ]; rw [map_mul, toZMod_evalPS_of_ms5 hp1Nr_ms5 m]; exact mul_ne_zero (by decide) hfTanP0_u
  have hlogD_u : PadicInt.toZMod logDZ ≠ 0 := by
    dsimp only [logDZ]; rw [map_mul, map_mul, toZMod_evalPS_of_ms5 hp1Dr_ms5 m, toZMod_evalPS_of_ms5 hdz2_ms5 m]
    exact mul_ne_zero (mul_ne_zero (by decide) (by decide)) hc2_u
  have hlog_cancel :
      log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 /
        (((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 * (c2m : ℚ_[7]))) /
        (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (fTanP0m : ℚ_[7]))) +
      log7 (qcPsi1Q7 .V3 m) = log7 ((logNZ : ℚ_[7]) / (logDZ : ℚ_[7])) := by
    have ha_ne : (((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 /
        (((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 * (c2m : ℚ_[7]))) /
        (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (fTanP0m : ℚ_[7])) ≠ 0 :=
      div_ne_zero (div_ne_zero (mul_ne_zero hHess_Q7 (pow_ne_zero 2 (hne_u l1m hl1m_u)))
        (mul_ne_zero (pow_ne_zero 2 (hne_u _ hDz_u)) (hne_u _ hc2_u))) (div_ne_zero (hne_u _ hDx_u) (hne_u _ hfTanP0_u))
    have hp1Nr_ev : evalPS (7 * m) (dvd_mul_right 7 m) psi1Nr_PS = (qcF4Prim p.1 p.2.1 p.2.2) ^ 3 * (lineL0 p.1 p.2.1 p.2.2) ^ 13 := by
      dsimp only [psi1Nr_PS, p]; simp only [qcF4Prim, lineL0, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    have hp1Dr_ev : evalPS (7 * m) (dvd_mul_right 7 m) psi1Dr_PS = p.2.2 ^ 9 * (lineL1 p.1 p.2.1 p.2.2) ^ 11 := by
      dsimp only [psi1Dr_PS, p]; simp only [lineL1, map_add, map_mul, map_pow]; rfl
    have hdz2_ev : evalPS (7 * m) (dvd_mul_right 7 m) dz2_PS = (qfDz p.1 p.2.1 p.2.2) ^ 2 := by
      dsimp only [dz2_PS, p]; simp only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    have hNr_ne : ((evalPS (7 * m) (dvd_mul_right 7 m) psi1Nr_PS : ℤ_[7]) : ℚ_[7]) ≠ 0 :=
      hne_u _ (by rw [toZMod_evalPS_of_ms5 hp1Nr_ms5 m]; decide)
    have hDr_ne : ((evalPS (7 * m) (dvd_mul_right 7 m) psi1Dr_PS : ℤ_[7]) : ℚ_[7]) ≠ 0 :=
      hne_u _ (by rw [toZMod_evalPS_of_ms5 hp1Dr_ms5 m]; decide)
    have hpsi1_eq : qcPsi1Q7 .V3 m =
        (((evalPS (7 * m) (dvd_mul_right 7 m) psi1Nr_PS : ℤ_[7]) : ℚ_[7]) * ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) /
        (((evalPS (7 * m) (dvd_mul_right 7 m) psi1Dr_PS : ℤ_[7]) : ℚ_[7]) * ((l1m : ℤ_[7]) : ℚ_[7]) ^ 2 *
          ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) := by
      unfold qcPsi1Q7 qcPsi1Num qcPsi1Den; rw [hp1Nr_ev, hp1Dr_ev]; dsimp only [l1m, lineL1, p]; push_cast; ring
    have hb_ne : qcPsi1Q7 .V3 m ≠ 0 := by
      rw [hpsi1_eq]; exact div_ne_zero (mul_ne_zero hNr_ne (hne_u _ hDx_u))
        (mul_ne_zero (mul_ne_zero hDr_ne (pow_ne_zero 2 (hne_u _ hl1m_u))) hHess_Q7)
    rw [← log7_mul ha_ne hb_ne]; congr 1
    rw [hpsi1_eq]; dsimp only [logNZ, logDZ]; rw [hdz2_ev]; push_cast
    set h := ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])
    set dx := ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])
    set dz := ((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])
    set c2q := (c2m : ℚ_[7])
    set fp0 := (fTanP0m : ℚ_[7])
    set l1q := ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7])
    set nr := ((evalPS (7 * m) (dvd_mul_right 7 m) psi1Nr_PS : ℤ_[7]) : ℚ_[7])
    set dr := ((evalPS (7 * m) (dvd_mul_right 7 m) psi1Dr_PS : ℤ_[7]) : ℚ_[7])
    have h1' : h ≠ 0 := hHess_Q7; have h2' : dx ≠ 0 := hne_u _ hDx_u; have h3' : dz ≠ 0 := hne_u _ hDz_u
    have h4' : c2q ≠ 0 := hne_u _ hc2_u; have h5' : fp0 ≠ 0 := hne_u _ hfTanP0_u
    have h6' : l1q ≠ 0 := hne_u l1m hl1m_u; have h7' : dr ≠ 0 := hDr_ne
    change ((h * l1q ^ 2 / (dz ^ 2 * c2q)) / (dx / fp0)) * ((nr * dx) / (dr * l1q ^ 2 * h)) =
      (nr * fp0) / (dr * dz ^ 2 * c2q)
    field_simp [h1', h2', h3', h4', h5', h6', h7']
  let fix_t : List (Disk11 × ℤ) := [(.P1, 1), (.P2, 2), (.P4, 1), (.P5, 2), (.P6, 1)]
  have hgroup :
      -(((3 : ℤ) : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .V3 m) (subD0Q7 3 T2_div hT2.deg) -
        (log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 /
          (((qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2 * (c2m : ℚ_[7]))) /
          (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (fTanP0m : ℚ_[7]))) +
         2 * h7LocQ7 (ptDiv0Q7 .V3 m) baseOffsetQ7 +
         (fix_t.map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 bk.1))).sum +
         ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 (tanV3_B3 j)) +
           h7LocQ7 (ptDiv0Q7 .V3 m) ⟨tinyDiv [(tanV3_B3 j, mt j, 0)], degDiv_tinyDiv _⟩)) +
        ((3 : ℤ) : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 .P1) + ((3 : ℤ) : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 .P4)) +
      log7 (qcPsi1Q7 .V3 m) - trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .V3 m))) =
      -(3 * h7LocQ7 (ptDiv0Q7 .V3 m) (subD0Q7 3 T2_div hT2.deg) -
        (2 * h7LocQ7 (ptDiv0Q7 .V3 m) baseOffsetQ7 +
         (fix_t.map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 bk.1))).sum +
         ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 (tanV3_B3 j)) +
           h7LocQ7 (ptDiv0Q7 .V3 m) ⟨tinyDiv [(tanV3_B3 j, mt j, 0)], degDiv_tinyDiv _⟩)) +
        3 * h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 .P1) + 3 * h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 .P4)) +
      log7 ((logNZ : ℚ_[7]) / (logDZ : ℚ_[7])) - trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .V3 m))) := by
    simp only [Int.cast_ofNat]; linear_combination hlog_cancel
  rw [hgroup, Fin.sum_univ_three]
  have hlogN_49 : mod5To49 (PadicInt.toZModPow 5 logNZ) = v3Eval49 v3_psi1N_rest5 y * v3Eval49 tanV3_fP05 y := by
    dsimp only [logNZ]; simp only [map_mul, mod5To49_evalPS_seven_mul _ _ hp1Nr_ms5 m, hfTanP0_49, hy]; rfl
  have hlogD_49 : mod5To49 (PadicInt.toZModPow 5 logDZ) =
      v3Eval49 v3_psi1D_rest5 y * v3Eval49 v3_dz2_5 y * v3Eval49 tanV3_c2_5 y := by
    dsimp only [logDZ]; simp only [map_mul, mod5To49_evalPS_seven_mul _ _ hp1Dr_ms5 m,
      mod5To49_evalPS_seven_mul _ _ hdz2_ms5 m, hc2_49, hy]; rfl
  have hlog_49 : mod5To49 (PadicInt.toZModPow 5 (log7 ((logNZ : ℚ_[7]) / (logDZ : ℚ_[7])))) =
      log7Mod49 ((v3Eval49 v3_psi1N_rest5 y * v3Eval49 tanV3_fP05 y) *
        (v3Eval49 v3_psi1D_rest5 y * v3Eval49 v3_dz2_5 y * v3Eval49 tanV3_c2_5 y)⁻¹) := by
    rw [mod5To49_log7_div_Z7 _ _ hlogN_u hlogD_u, hlogN_49, hlogD_49]
  simp only [fix_t, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, one_mul,
    tanV3_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    map_sub, map_add, map_neg, map_mul, map_ofNat, map_intCast, hlog_49,
    toZModPow5_trueGlobalQ1_disk, mod5To49_globalQ1Disk5, hT2_49,
    toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To49_h7TinyBaseOffset5,
    hbase49 .P1 (by decide) (by decide), hbase49 .P2 (by decide) (by decide),
    hbase49 .P4 (by decide) (by decide), hbase49 .P5 (by decide) (by decide),
    hbase49 .P6 (by decide) (by decide), hbase49 .V0 (by decide) (by decide),
    hbase49 .V1 (by decide) (by decide), hbase49 .V2 (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V3 .V0 (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V3 .V1 (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V3 .V2 (by decide) (by decide),
    mod5To49_eq_henselM49 (hmt_4 0), mod5To49_eq_henselM49 (hmt_4 1), mod5To49_eq_henselM49 (hmt_4 2), hy]
  unfold v3H1_49 v3Tiny49; ring

private lemma v3_H2_zero (m : ℤ_[7]) (y : ZMod (7 ^ 2)) (hy : mod5To49 (PadicInt.toZModPow 5 m) = y)
    (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2))
    (h2 : qcH2 .V3 m T2_div T3_div hT2.deg hT3.deg = 0) : v3H2_49 y = 0 := by
  rcases v3_T2_49_eq m y hy T2_div hT2 with ⟨hd_T2, hT2_49⟩
  rcases t3V3_decomp m T3_div hT3 with ⟨f3Q, f3P0, mT3, hf3Q_u, hf3P0_u, hf3Q5, hf3P05, hmT3_4, hd_T3, hv_T3⟩
  rcases toModSer5_coords .V3 with ⟨hxV3, hyV3, hzV3⟩
  have hL1_ms5 : toModSer5 ((diskSpec .V3).xPS + (diskSpec .V3).yPS + (diskSpec .V3).zPS) = v3_L1_5 := by
    simp only [map_add, hxV3, hyV3, hzV3]; decide +kernel
  have hbase49 : ∀ (B : Disk11) (hBV : .V3 ≠ B) (hB0 : B ≠ .P0),
      mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V3 m) (baseAltQ7 B))) = v3Base49 B y := fun B hBV hB0 => by
    rw [toZModPow5_h7LocQ7_ptDiv0_baseAlt .V3 B hBV hB0 m, map_add, mod5To49_h7TinyBaseAlt5, hy]; rfl
  let l1m : ℤ_[7] := (diskParam .V3 m).1 + (diskParam .V3 m).2.1 + (diskParam .V3 m).2.2
  have hl1m_eq : l1m = evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec .V3).xPS + (diskSpec .V3).yPS + (diskSpec .V3).zPS) := by
    simp only [l1m, map_add]; rfl
  have hl1m_u : PadicInt.toZMod l1m ≠ 0 := by rw [hl1m_eq, toZMod_evalPS_of_ms5 hL1_ms5 m]; decide
  have hev49_of5 : ∀ (a : ℤ_[7]) (s : ModSer5), PadicInt.toZModPow 5 a = evalModSer5AtSevenMul s (PadicInt.toZModPow 5 m) →
      mod5To49 (PadicInt.toZModPow 5 a) = v3Eval49 s y := fun a s ha => by
    rw [ha]; unfold evalModSer5AtSevenMul v3Eval49; simp only [map_add, map_mul, map_pow, map_ofNat, hy]
    have h72 : (7 : ZMod (7 ^ 2)) ^ 2 = 0 := by decide
    have h73 : (7 : ZMod (7 ^ 2)) ^ 3 = 0 := by decide
    have h74 : (7 : ZMod (7 ^ 2)) ^ 4 = 0 := by decide
    rw [mul_pow, mul_pow, mul_pow, h72, h73, h74]; ring
  have h0 := congrArg (fun x => mod5To49 (PadicInt.toZModPow 5 x)) h2
  rw [map_zero, map_zero] at h0; rw [← h0]
  unfold qcH2
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .V3 .P1 (by decide) (by decide) m
  have hd_P2 := disjoint_ptDiv0Q7_baseAltQ7 .V3 .P2 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .V3 .P4 (by decide) (by decide) m
  have hd_2P2 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P2
  have hd_2P4 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P4
  have hd_a := disjoint_support_sub hd_T3 hd_T2
  have hd_b := disjoint_support_sub hd_a hd_P1
  have hd_c := disjoint_support_add hd_b hd_2P2
  rw [Eclean2Q7_eq, h7LocQ7_sub_right hd_c hd_2P4, h7LocQ7_add_right hd_b hd_2P2,
    h7LocQ7_sub_right hd_a hd_P1, h7LocQ7_sub_right hd_T3 hd_T2,
    h7LocQ7_zsmul_right 2 hd_P2, h7LocQ7_zsmul_right 2 hd_P4]
  have hpsi2N_ms5 : toModSer5 (qcPsi2Num (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) = v3_psi2N5 := by
    simp only [qcPsi2Num, qcG5Prim, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hxV3, hyV3, hzV3]; decide +kernel
  have hpsi2D_ms5 : toModSer5 (qcPsi2Den (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) = v3_psi2D5 := by
    simp only [qcPsi2Den, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hxV3, hyV3, hzV3]; decide +kernel
  have hp2N_eq : qcPsi2Num (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2 =
      evalPS (7 * m) (dvd_mul_right 7 m) (qcPsi2Num (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) := by
    simp only [qcPsi2Num, qcG5Prim, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; rfl
  have hp2D_eq : qcPsi2Den (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2 =
      evalPS (7 * m) (dvd_mul_right 7 m) (qcPsi2Den (diskSpec .V3).xPS (diskSpec .V3).yPS (diskSpec .V3).zPS) := by
    simp only [qcPsi2Den, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
  have hu2N : PadicInt.toZMod (qcPsi2Num (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2) ≠ 0 := by
    rw [hp2N_eq, toZMod_evalPS_of_ms5 hpsi2N_ms5 m]; decide
  have hu2D : PadicInt.toZMod (qcPsi2Den (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2) ≠ 0 := by
    rw [hp2D_eq, toZMod_evalPS_of_ms5 hpsi2D_ms5 m]; decide
  have hpsi2_log49 : mod5To49 (PadicInt.toZModPow 5 (log7 (qcPsi2Q7 .V3 m))) =
      log7Mod49 (v3Eval49 v3_psi2N5 y * (v3Eval49 v3_psi2D5 y)⁻¹) := by
    unfold qcPsi2Q7; rw [mod5To49_log7_div_Z7 _ _ hu2N hu2D, hp2N_eq, hp2D_eq,
      mod5To49_evalPS_seven_mul _ _ hpsi2N_ms5 m, mod5To49_evalPS_seven_mul _ _ hpsi2D_ms5 m, hy]; rfl
  have hT3_49 : mod5To49 (PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 .V3 m) (subD0Q7 4 T3_div hT3.deg))) =
      log7Mod49 (v3Eval49 t3V3_fQ5 y * ((v3Eval49 v3_L1_5 y) ^ 3 * v3Eval49 t3V3_fP05 y)⁻¹) +
      (-2 : ZMod (7 ^ 2)) * (mod5To49 (h7BaseDiv0BaseOffset5 .V3) + h7TinyBaseOffset49 .V3 y) +
      (mod5To49 (baseHeightW5 .V3 2) + h7TinyW49 2 .V3 y) - 2 * v3Base49 .P1 y -
      ((v3Base49 .P3 y + v3Tiny49 .P3 (henselM49 (t3V3_m4 0) (t3V3_s5 0) y)) +
       (v3Base49 .P5 y + v3Tiny49 .P5 (henselM49 (t3V3_m4 1) (t3V3_s5 1) y)) +
       (v3Base49 .V1 y + v3Tiny49 .V1 (henselM49 (t3V3_m4 2) (t3V3_s5 2) y))) := by
    have hlog_eq : ((f3Q : ℚ_[7]) / (((diskParam .V3 m).1 : ℚ_[7]) + (diskParam .V3 m).2.1 + (diskParam .V3 m).2.2) ^ 3) / (f3P0 : ℚ_[7]) =
        (f3Q : ℚ_[7]) / ((l1m ^ 3 * f3P0 : ℤ_[7]) : ℚ_[7]) := by
      have h1' : (((diskParam .V3 m).1 : ℚ_[7]) + (diskParam .V3 m).2.1 + (diskParam .V3 m).2.2) = (l1m : ℚ_[7]) := by simp [l1m]
      rw [h1', PadicInt.coe_mul, PadicInt.coe_pow, div_div]
    have hden_u : PadicInt.toZMod (l1m ^ 3 * f3P0) ≠ 0 := by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 3 hl1m_u) hf3P0_u
    have hT3_log49 : mod5To49 (PadicInt.toZModPow 5 (log7 ((f3Q : ℚ_[7]) / ((l1m ^ 3 * f3P0 : ℤ_[7]) : ℚ_[7])))) =
        log7Mod49 (v3Eval49 t3V3_fQ5 y * ((v3Eval49 v3_L1_5 y) ^ 3 * v3Eval49 t3V3_fP05 y)⁻¹) := by
      rw [mod5To49_log7_div_Z7 _ _ hf3Q_u hden_u, map_mul, map_mul, map_pow, map_pow, hl1m_eq,
        mod5To49_evalPS_seven_mul _ _ hL1_ms5 m, hev49_of5 f3Q t3V3_fQ5 hf3Q5, hev49_of5 f3P0 t3V3_fP05 hf3P05, hy]; rfl
    rw [hv_T3, hlog_eq, Fin.sum_univ_three]
    simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.cast_one, rlineWDiv_three, t3V3_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      map_sub, map_add, map_mul, map_intCast, map_ofNat, hT3_log49,
      toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To49_h7TinyBaseOffset5,
      toZModPow5_h7LocQ7_ptDiv0_WBasis, mod5To49_h7TinyW5,
      hbase49 .P1 (by decide) (by decide), hbase49 .P3 (by decide) (by decide),
      hbase49 .P5 (by decide) (by decide), hbase49 .V1 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V3 .P3 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V3 .P5 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .V3 .V1 (by decide) (by decide),
      mod5To49_eq_henselM49 (hmT3_4 0), mod5To49_eq_henselM49 (hmT3_4 1), mod5To49_eq_henselM49 (hmT3_4 2), hy]
    unfold v3Tiny49; ring
  simp only [map_sub, map_add, map_neg, map_mul, map_intCast, hpsi2_log49,
    toZModPow5_trueGlobalQ2_disk, mod5To49_globalQ2Disk5, hy,
    hT3_49, hT2_49, hbase49 .P1 (by decide) (by decide), hbase49 .P2 (by decide) (by decide),
    hbase49 .P4 (by decide) (by decide)]
  unfold v3H2_49; ring

/-- **Vacant Disk `V3` Elimination**: no rational point with `qcHessPrim ≠ 0` lies in the residue disk `V3`. -/
theorem disk_V3_elim (m : ℤ_[7]) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2))
    (hHess : qcHessPrim (diskParam .V3 m).1 (diskParam .V3 m).2.1 (diskParam .V3 m).2.2 ≠ 0)
    (h1 : qcH1 .V3 m T2_div hT2.deg = 0)
    (h2 : qcH2 .V3 m T2_div T3_div hT2.deg hT3.deg = 0) : False := by
  obtain ⟨y, hy⟩ : ∃ y : ZMod (7 ^ 2), mod5To49 (PadicInt.toZModPow 5 m) = y := ⟨_, rfl⟩
  rcases v3_no_root_mod49 y with hne | hne
  · exact hne (v3_H1_zero m y hy T2_div hT2 hHess h1)
  · exact hne (v3_H2_zero m y hy T2_div T3_div hT2 hT3 h2)

end BdmtvSplitCartan13.Stage4

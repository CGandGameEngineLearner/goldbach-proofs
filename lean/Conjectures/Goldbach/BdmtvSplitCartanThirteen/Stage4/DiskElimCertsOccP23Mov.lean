import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertOccLift

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied Disks `P2`/`P3` Moving Cubics
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ## Occupied Disk `P2` (`H₁` and `H₂` mod `49`, `N = 3`, `g₁ = 4 mod 7`) -/
/-! ### Moving Cubic `t2P2` (`T2` on `P2`, `r=0, M=5, lam=0, rlines=[], fix=[('P1', 4), ('P4', 2)], B3=['P3', 'P5', 'V3']`) -/
def t2P2_e0 : Stage2.V 3 ℤ := mkV3 1 (-2) 1 0 0 0 0 0 0 0
def t2P2_b : Fin 3 → Stage2.V 3 ℤ := ![
  mkV3 3 (-4) 0 0 0 1 0 0 0 0,
  mkV3 11 (-16) 0 1 3 0 0 0 1 0,
  mkV3 7 (-9) 0 0 1 0 0 0 0 1]
def t2P2_invD5 : ModSer5 := ⟨12882, 15701, 2473, 5199, 5921⟩
def t2P2_pw5 : Fin 3 → ModSer5 := ![⟨3523, 11121, 3041, 14757, 5252⟩, ⟨7434, 5738, 6502, 6618, 11407⟩, ⟨3490, 14172, 4296, 6820, 9764⟩]
def t2P2_qv5 : Fin 3 → ModSer5 := ![⟨4525, 14808, 15987, 3830, 13158⟩, ⟨3361, 14480, 13824, 1947, 338⟩, ⟨4138, 7459, 15, 9150, 12113⟩]
def t2P2_invDisc5 : ModSer5 := ⟨317, 10904, 13956, 584, 5905⟩
def t2P2_va5 : Fin 3 → ModSer5 := ![⟨14707, 11552, 6690, 7268, 2347⟩, ⟨16795, 14702, 14681, 15373, 2230⟩, ⟨8436, 45, 11186, 5271, 13458⟩]
def t2P2_M5 : Matrix (Fin 3) (Fin 3) ModSer5 := ![![⟨12081, 14323, 11156, 15607, 14260⟩, ⟨15065, 6742, 14944, 15846, 5382⟩, ⟨5828, 12439, 12178, 13327, 12967⟩], ![⟨8401, 4404, 15833, 9839, 10848⟩, ⟨5001, 2365, 5284, 1367, 5538⟩, ⟨3066, 10162, 3531, 15333, 9251⟩], ![⟨10503, 12920, 675, 11862, 13957⟩, ⟨7171, 3108, 8689, 14506, 3391⟩, ⟨12050, 14660, 447, 13329, 9171⟩]]
def t2P2_invM7 : Matrix (Fin 3) (Fin 3) (ZMod 7) := ![![5, 5, 5], ![3, 1, 3], ![6, 1, 4]]
def t2P2_rhs5 : Fin 3 → ModSer5 := ![⟨2060, 14661, 630, 5184, 13026⟩, ⟨16001, 7259, 9773, 1228, 10137⟩, ⟨5008, 8985, 5242, 12394, 9401⟩]
def t2P2_beta5 : Fin 3 → ModSer5 := ![⟨16778, 11732, 5439, 9059, 12960⟩, ⟨7, 5464, 11344, 7543, 2971⟩, ⟨2, 5579, 9669, 14567, 13667⟩]
def t2P2_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨5, 16704, 7100, 10435, 15967⟩ ⟨16791, 314, 12245, 14499, 12919⟩ ⟨1, 0, 0, 0, 0⟩ ⟨7, 5464, 11344, 7543, 2971⟩ ⟨23, 5164, 10087, 3582, 5773⟩ ⟨16778, 11732, 5439, 9059, 12960⟩ ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ ⟨7, 5464, 11344, 7543, 2971⟩ ⟨2, 5579, 9669, 14567, 13667⟩
def t2P2_B3 : Fin 3 → Disk11 := ![.P3, .P5, .V3]
def t2P2_m4 : Fin 3 → ℕ := ![1075, 1072, 886]
def t2P2_s5 : Fin 3 → ModSer5 := ![⟨0, 2900, 10525, 1489, 14387⟩, ⟨0, 2216, 9982, 4424, 15543⟩, ⟨0, 14912, 1489, 15167, 5750⟩]
def t2P2_pwQ : Fin 3 → TruncSerQ 1 := ![⟨![((-3 : ℚ) / 520)]⟩, ⟨![((7 : ℚ) / 52)]⟩, ⟨![((-89 : ℚ) / 130)]⟩]
def t2P2_qvQ : Fin 3 → TruncSerQ 1 := ![⟨![((1 : ℚ) / 26)]⟩, ⟨![((-2 : ℚ) / 5)]⟩, ⟨![((58 : ℚ) / 65)]⟩]
def t2P2_vaQ : Fin 3 → TruncSerQ 1 := ![⟨![((7 : ℚ) / 8)]⟩, ⟨![(-12 : ℚ)]⟩, ⟨![((65 : ℚ) / 2)]⟩]
def t2P2_fA0Q : Stage2.V 3 ℚ := mkV3 5 (-16 : ℚ) 1 7 23 (-29 : ℚ) 0 0 7 2
lemma t2P2_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P2_e0) ∈
    Stage2.homSpace 3 ((([] : List (Fin 4)).map (RLineF ℚ_[7])).sum + ([(.P1, 4), (.P4, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [] (by decide) [(.P1, 4), (.P4, 2)] (by decide) t2P2_e0 (fun l hl => by simp at hl) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_P1_k4 t2P2_e0 hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P4_k2 t2P2_e0 hfQ (by decide +kernel))
lemma t2P2_hb_R (s : Fin 3) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P2_b s)) ∈
    Stage2.homSpace 3 ((([] : List (Fin 4)).map (RLineF ℚ_[7])).sum + ([(.P1, 4), (.P4, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [] (by decide) [(.P1, 4), (.P4, 2)] (by decide) (t2P2_b 0) (fun l hl => by simp at hl) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_P1_k4 (t2P2_b 0) hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P4_k2 (t2P2_b 0) hfQ (by decide +kernel))
  · exact mem_homSpace_occ [] (by decide) [(.P1, 4), (.P4, 2)] (by decide) (t2P2_b 1) (fun l hl => by simp at hl) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_P1_k4 (t2P2_b 1) hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P4_k2 (t2P2_b 1) hfQ (by decide +kernel))
  · exact mem_homSpace_occ [] (by decide) [(.P1, 4), (.P4, 2)] (by decide) (t2P2_b 2) (fun l hl => by simp at hl) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_P1_k4 (t2P2_b 2) hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P4_k2 (t2P2_b 2) hfQ (by decide +kernel))
lemma t2P2_disj (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 3 E (t2DenW (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2)) :
    Disjoint ((([] : List (Fin 4)).map (RLineF ℚ_[7])).sum + (([(.P1, 4), (.P4, 2)] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t2P2_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT2ChowW (-t) 1 c (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t2_chow_poly_spec .P2 0 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E (([] : List (Fin 4)) : List (Fin 4)) ([(.P1, 4), (.P4, 2)] : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; simp at hl
    · intro bk hbk; rcases List.mem_cons.mp hbk with rfl | hbk
      · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (1 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P2 .P1 m 0 1 (by decide +kernel))
      · rcases List.mem_singleton.mp hbk with rfl
        exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P2 .P4 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P3 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P2 .P3 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P2 .P5 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V3 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P2 .V3 m m' 0 (by decide +kernel))
theorem t2P2_cert :
    ∃ (vA : Fin 3 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 0 (t2PwPS .P2 0) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P2_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t2PwPS .P2 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P2_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P2_b s)) hM_det)) (t2P2_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t2PwPS .P2 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P2_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P2_b s)) hM_det)) (t2P2_B3 j)))) ≠ 0),
      let fA := chowMovingF 0 (t2PwPS .P2 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P2_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P2_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t2P2_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t2P2_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t2P2_B3 j) (m0 j) (h0 j) (h1 j)) = t2P2_s5 j) ∧
      (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P2_fA0Q) ∧
      (∀ (E0 : Stage2.Div ℚ_[7]), IsChowWDiv 3 E0 (t2DenW (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2) (fun a b c => qcT2ChowW a b c (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2) → let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA); ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q = (([] : List (Fin 4)).map (RLineF ℚ_[7])).sum + ([(.P1, (4 : ℤ)), (.P4, (2 : ℤ))].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum + E0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t2P2_B3 j) (m0 j))) 1) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 3 E (t2DenW (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2) (fun a b c => qcT2ChowW a b c (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t2P2_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2P2_m4 j) (t2P2_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P2 m).1.support (subD0Q7 3 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P2 m) (subD0Q7 3 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) / (((diskParam .P2 m).1 : ℚ_[7]) + (diskParam .P2 m).2.1 + (diskParam .P2 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + ((([] : List (Fin 4)).length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P2 m) baseOffsetQ7 + (([] : List (Fin 4)).map (fun l => h7LocQ7 (ptDiv0Q7 .P2 m) (rlineWDiv l))).sum - ([(.P1, (4 : ℤ)), (.P4, (2 : ℤ))].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 (t2P2_B3 j)) + h7LocQ7 (ptDiv0Q7 .P2 m) ⟨tinyDiv [(t2P2_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases toModSer5_t2PwQv .P2 0 t2P2_invD5 (by decide +kernel) t2P2_pw5 t2P2_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hPw5, hQv5⟩
  rcases certify_chowVA0 (t2PwPS .P2 0) (t2QvPS .P2 0) t2P2_pw5 t2P2_qv5 t2P2_invDisc5 t2P2_va5 hPw5 hQv5 (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hD_u, hVA5, hVA_all⟩
  let vA := chowVA 0 (t2PwPS .P2 0) (t2QvPS .P2 0) (fun _ h => by omega) hD_u (fun _ _ h => by omega)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P2 0 (t2PwPS .P2 0) vA t2P2_pw5 t2P2_va5 hPw5 hVA5
    (fun m _ => ⟨(hVA_all m).1, fun _ _ => trivial⟩) (t2QvPS .P2 0) (fun m _ => (hVA_all m).2) ([] : List (Fin 4)) [(.P1, 4), (.P4, 2)] t2P2_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t2P2_e0 t2P2_b t2P2_he0_R t2P2_hb_R t2P2_M5 t2P2_rhs5 t2P2_beta5 t2P2_fA5
    (by dsimp only; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t2P2_M5 t2P2_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(3, 0, 0), by decide⟩, by decide⟩
    t2P2_m4 t2P2_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt ([] : List (Fin 4)) [(.P1, 4), (.P4, 2)] (t2P2_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  rcases toTruncSerQ7_t2PwQv_mul .P2 0 (TruncSerQ.trunc (by decide : 1 ≤ 6) 1) (TruncSerQ.trunc (by decide : 1 ≤ 6) (TruncSerQ.lin 6 1)) (TruncSerQ.trunc (by decide : 1 ≤ 6) wQ6_P2) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P2_6.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2⟩ t2P2_pwQ t2P2_qvQ (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel) with ⟨hPwQ_full, hQvQ_full⟩
  have hVAQ : ∀ i, toTruncSerQ7Hom 1 (vA i) = truncSerQToQ7 1 (t2P2_vaQ i) :=
    toTruncSerQ7_chowVA (t2PwPS .P2 0) (t2QvPS .P2 0) _ hD_u _ t2P2_pwQ t2P2_qvQ hPwQ_full hQvQ_full t2P2_vaQ (by intro i; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
  have hfA0_rat := chowMovingF_const_eq_rat 0 (t2PwPS .P2 0) vA t2P2_e0 t2P2_b hM_det (fun i => (t2P2_pwQ i).coeff ⟨0, by omega⟩) (fun i => (t2P2_vaQ i).coeff ⟨0, by omega⟩) (![(-29 : ℚ), 7, 2]) t2P2_fA0Q
    (fun i => by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hPwQ_full i))
    (fun i => by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hVAQ i))
    (by dsimp only; funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, hfA0_rat, (fun E0 hE0 => divHom_chowMovingF_at_zero (by omega) (by omega) 0 (t2PwPS .P2 0) (t2QvPS .P2 0) vA (hVA_all 0) ([] : List (Fin 4)) [(.P1, 4), (.P4, 2)] t2P2_B3 (by decide) (by decide) t2P2_e0 t2P2_b t2P2_he0_R t2P2_hb_R hM_det m0 t2P2_fA5 hfA5 ⟨⟨(3, 0, 0), by decide⟩, by decide⟩ h0 h1 (fun j m' => notMem_R_eff_pt ([] : List (Fin 4)) [(.P1, 4), (.P4, 2)] (t2P2_B3 j) m' (by fin_cases j <;> decide)) E0 _ _ hE0 (t2_chow_poly_spec .P2 0 0) (t2P2_disj 0 E0 hE0).1 (t2P2_disj 0 E0 hE0).2), (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t2_chow_poly_spec .P2 0 m) (t2P2_disj m E hE).1 (t2P2_disj m E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩
/-! ### Moving Cubic `t3P2` (`T3` on `P2`, `r=0, M=5, lam=0, rlines=[0], fix=[('P1', 2)], B3=['P4', 'P6', 'V3']`) -/
def t3P2_e0 : Stage2.V 3 ℤ := mkV3 0 1 3 0 0 0 0 0 0 0
def t3P2_b : Fin 4 → Stage2.V 3 ℤ := ![
  mkV3 0 0 0 1 3 0 0 0 0 0,
  mkV3 0 0 0 (-1) 0 9 0 0 0 0,
  mkV3 (-9) (-36) 0 32 0 0 0 0 57 0,
  mkV3 9 36 0 (-32) 0 0 0 0 0 171]
def t3P2_invD5 : ModSer5 := ⟨11149, 12150, 1672, 5842, 1436⟩
def t3P2_g5 : Fin 15 → ModSer5 := ![⟨1, 0, 0, 0, 0⟩, ⟨8898, 14275, 9125, 3253, 5571⟩, ⟨7909, 5989, 9481, 16437, 13518⟩, ⟨12358, 6702, 4058, 3539, 538⟩, ⟨0, 6179, 9283, 9982, 11507⟩, ⟨15327, 6604, 15235, 14928, 229⟩, ⟨7416, 11485, 489, 15976, 11005⟩, ⟨4449, 15048, 12658, 1070, 6705⟩, ⟨6179, 12249, 241, 689, 9524⟩, ⟨15821, 11984, 15538, 1564, 7057⟩, ⟨10876, 2181, 5386, 3972, 7912⟩, ⟨4449, 4420, 4889, 8737, 13550⟩, ⟨13842, 10237, 2121, 4733, 1219⟩, ⟨8898, 12300, 9865, 4694, 3539⟩, ⟨5932, 291, 1741, 9742, 3713⟩]
def t3P2_pw5 : Fin 4 → ModSer5 := ![⟨5932, 291, 1741, 9742, 3713⟩, ⟨2965, 6570, 14686, 12074, 15588⟩, ⟨15821, 11984, 15538, 1564, 7057⟩, ⟨1480, 10203, 1572, 1879, 16578⟩]
def t3P2_qv5 : Fin 4 → ModSer5 := ![⟨7909, 4507, 6942, 12113, 13268⟩, ⟨10876, 2181, 5386, 3972, 7912⟩, ⟨9391, 5322, 16318, 831, 5802⟩, ⟨8898, 14275, 9125, 3253, 5571⟩]
def t3P2_invDisc5 : ModSer5 := ⟨3621, 4970, 4387, 9198, 13992⟩
def t3P2_va5 : Fin 4 → ModSer5 := ![⟨18, 8479, 4518, 3987, 3202⟩, ⟨8313, 12221, 13223, 11179, 1716⟩, ⟨8538, 4757, 16532, 3360, 7947⟩, ⟨16756, 8253, 4047, 5219, 1568⟩]
def t3P2_M5 : Matrix (Fin 4) (Fin 4) ModSer5 := ![![⟨16802, 16784, 8263, 15806, 11700⟩, ⟨8428, 12758, 7057, 7508, 3728⟩, ⟨8755, 14063, 12301, 4698, 5413⟩, ⟨1045, 2575, 15510, 6500, 14146⟩], ![⟨28, 125, 9139, 9393, 1488⟩, ⟨8281, 16031, 6827, 8651, 6035⟩, ⟨14997, 5209, 9769, 8513, 10710⟩, ⟨2832, 15405, 8992, 12555, 10720⟩], ![⟨16763, 4011, 3149, 12587, 10400⟩, ⟨8584, 9534, 730, 340, 16564⟩, ⟨2726, 6417, 6921, 428, 3680⟩, ⟨12833, 12513, 9907, 12754, 5120⟩], ![⟨17, 8457, 226, 12121, 9427⟩, ⟨16739, 16458, 15819, 6322, 11906⟩, ⟨15770, 5614, 10193, 13027, 7467⟩, ⟨5080, 4296, 3138, 4465, 11068⟩]]
def t3P2_invM7 : Matrix (Fin 4) (Fin 4) (ZMod 7) := ![![4, 5, 0, 0], ![3, 6, 5, 6], ![6, 3, 1, 6], ![6, 5, 1, 6]]
def t3P2_rhs5 : Fin 4 → ModSer5 := ![⟨8417, 12677, 2474, 1338, 11614⟩, ⟨16735, 3828, 2342, 10264, 3715⟩, ⟨12716, 8957, 1479, 7394, 16342⟩, ⟨8361, 8243, 10027, 7622, 8549⟩]
def t3P2_beta5 : Fin 4 → ModSer5 := ![⟨5602, 11205, 11209, 11216, 11291⟩, ⟨7469, 5604, 7463, 14966, 16681⟩, ⟨4423, 12089, 9732, 14149, 15362⟩, ⟨688, 6487, 393, 6685, 4127⟩]
def t3P2_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨16806, 3, 16791, 52, 16534⟩ ⟨16804, 12, 16743, 208, 15715⟩ ⟨3, 0, 0, 0, 0⟩ ⟨4, 16795, 68, 16607, 1183⟩ ⟨16806, 1, 13, 34, 259⟩ ⟨16800, 15, 16746, 238, 15673⟩ ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ ⟨6, 16793, 93, 16564, 1670⟩ ⟨16806, 15, 16782, 259, 16630⟩
def t3P2_B3 : Fin 3 → Disk11 := ![.P4, .P6, .V3]
def t3P2_m4 : Fin 3 → ℕ := ![0, 2007, 2074]
def t3P2_s5 : Fin 3 → ModSer5 := ![⟨0, 16802, 43, 16243, 10061⟩, ⟨0, 3060, 4098, 4914, 16263⟩, ⟨0, 9909, 9383, 7481, 484⟩]
def t3P2_mon (m : Stage2.ReducedMon 3) : Fin 4 → ModSer5 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨8401, 4196, 2127, 13966, 10086⟩, ⟨12, 12627, 16606, 13788, 14639⟩, ⟨8387, 12585, 411, 1372, 3107⟩, ⟨6, 8403, 8199, 15496, 7650⟩]
  | 2, 1, 0 => ![⟨16804, 16793, 8357, 8185, 14027⟩, ⟨15, 8472, 12800, 15550, 9015⟩, ⟨8382, 16711, 10305, 9798, 2490⟩, ⟨8, 27, 12591, 8221, 6816⟩]
  | 2, 0, 1 => ![⟨8400, 12586, 1992, 2428, 8260⟩, ⟨19, 12707, 555, 2600, 1359⟩, ⟨4172, 8251, 12879, 5474, 16132⟩, ⟨8415, 8448, 14870, 11526, 6083⟩]
  | 1, 2, 0 => ![⟨16805, 16796, 16758, 8112, 10995⟩, ⟨10, 56, 8635, 13967, 5216⟩, ⟨16793, 16725, 8109, 10909, 14448⟩, ⟨5, 25, 43, 8636, 4939⟩]
  | 1, 1, 1 => ![⟨16806, 16803, 8373, 8167, 235⟩, ⟨6, 23, 168, 9680, 9962⟩, ⟨16797, 12569, 3949, 11764, 4253⟩, ⟨4, 8413, 61, 6764, 1496⟩]
  | 1, 0, 2 => ![⟨8406, 12621, 6381, 3603, 14708⟩, ⟨8391, 16727, 1718, 6248, 4985⟩, ⟨8422, 8520, 4717, 14322, 12783⟩, ⟨16800, 16771, 16702, 1662, 7474⟩]
  | 0, 3, 0 => ![⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩]
  | 0, 2, 1 => ![⟨2, 11, 49, 8695, 5812⟩, ⟨16797, 16751, 8172, 2840, 11591⟩, ⟨15, 82, 8698, 5898, 2359⟩, ⟨16801, 16782, 16764, 8171, 11868⟩]
  | 0, 1, 2 => ![⟨5, 22, 8511, 9095, 2310⟩, ⟨16781, 8289, 3671, 15511, 4675⟩, ⟨8443, 8572, 15411, 288, 5811⟩, ⟨16792, 16761, 4094, 11865, 6999⟩]
  | 0, 0, 3 => ![⟨8410, 4218, 6368, 1555, 5045⟩, ⟨8369, 16720, 10189, 10089, 16750⟩, ⟨4255, 4330, 14029, 6468, 10990⟩, ⟨8383, 16782, 14734, 12168, 2100⟩]
  | _, _, _ => 0
lemma t3P2_hmon_0 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P2_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P2_va5
    quotMul t3P2_pw5 (quotMul t3P2_pw5 (quotPow t3P2_pw5 xQ m.1.1) (quotPow t3P2_pw5 yQ m.1.2.1))
      (quotPow t3P2_pw5 t3P2_va5 m.1.2.2) 0 = t3P2_mon m 0 := by
  dsimp only; revert m; decide +kernel
lemma t3P2_hmon_1 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P2_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P2_va5
    quotMul t3P2_pw5 (quotMul t3P2_pw5 (quotPow t3P2_pw5 xQ m.1.1) (quotPow t3P2_pw5 yQ m.1.2.1))
      (quotPow t3P2_pw5 t3P2_va5 m.1.2.2) 1 = t3P2_mon m 1 := by
  dsimp only; revert m; decide +kernel
lemma t3P2_hmon_2 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P2_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P2_va5
    quotMul t3P2_pw5 (quotMul t3P2_pw5 (quotPow t3P2_pw5 xQ m.1.1) (quotPow t3P2_pw5 yQ m.1.2.1))
      (quotPow t3P2_pw5 t3P2_va5 m.1.2.2) 2 = t3P2_mon m 2 := by
  dsimp only; revert m; decide +kernel
lemma t3P2_hmon_3 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P2_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P2_va5
    quotMul t3P2_pw5 (quotMul t3P2_pw5 (quotPow t3P2_pw5 xQ m.1.1) (quotPow t3P2_pw5 yQ m.1.2.1))
      (quotPow t3P2_pw5 t3P2_va5 m.1.2.2) 3 = t3P2_mon m 3 := by
  dsimp only; revert m; decide +kernel
lemma t3P2_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P2_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P2_va5
    quotMul t3P2_pw5 (quotMul t3P2_pw5 (quotPow t3P2_pw5 xQ m.1.1) (quotPow t3P2_pw5 yQ m.1.2.1))
      (quotPow t3P2_pw5 t3P2_va5 m.1.2.2) i = t3P2_mon m i := by
  fin_cases i
  · exact t3P2_hmon_0 m
  · exact t3P2_hmon_1 m
  · exact t3P2_hmon_2 m
  · exact t3P2_hmon_3 m
def t3P2_gQ : Fin 15 → TruncSerQ 2 := ![⟨![1, 0]⟩, ⟨![((3 : ℚ) / 17), ((-1287 : ℚ) / 578)]⟩, ⟨![((-3 : ℚ) / 17), ((-300 : ℚ) / 289)]⟩, ⟨![((-3 : ℚ) / 34), ((-515 : ℚ) / 1156)]⟩, ⟨![0, ((-3 : ℚ) / 68)]⟩, ⟨![((101 : ℚ) / 34), ((1923 : ℚ) / 578)]⟩, ⟨![((39 : ℚ) / 34), ((-435 : ℚ) / 578)]⟩, ⟨![((3 : ℚ) / 34), ((243 : ℚ) / 1156)]⟩, ⟨![((-3 : ℚ) / 68), ((-107 : ℚ) / 2312)]⟩, ⟨![((45 : ℚ) / 17), ((1134 : ℚ) / 289)]⟩, ⟨![((15 : ℚ) / 17), ((93 : ℚ) / 578)]⟩, ⟨![((3 : ℚ) / 34), ((48 : ℚ) / 289)]⟩, ⟨![((16 : ℚ) / 17), ((461 : ℚ) / 289)]⟩, ⟨![((3 : ℚ) / 17), ((39 : ℚ) / 578)]⟩, ⟨![((2 : ℚ) / 17), ((64 : ℚ) / 289)]⟩]
def t3P2_pwQ : Fin 4 → TruncSerQ 2 := ![⟨![((2 : ℚ) / 17), ((64 : ℚ) / 289)]⟩, ⟨![((-16 : ℚ) / 17), ((-461 : ℚ) / 289)]⟩, ⟨![((45 : ℚ) / 17), ((1134 : ℚ) / 289)]⟩, ⟨![((-101 : ℚ) / 34), ((-1923 : ℚ) / 578)]⟩]
def t3P2_qvQ : Fin 4 → TruncSerQ 2 := ![⟨![((-3 : ℚ) / 17), ((-39 : ℚ) / 578)]⟩, ⟨![((15 : ℚ) / 17), ((93 : ℚ) / 578)]⟩, ⟨![((-39 : ℚ) / 34), ((435 : ℚ) / 578)]⟩, ⟨![((3 : ℚ) / 17), ((-1287 : ℚ) / 578)]⟩]
def t3P2_vaQ : Fin 4 → TruncSerQ 2 := ![⟨![18, ((151 : ℚ) / 2)]⟩, ⟨![((-181 : ℚ) / 2), ((-1537 : ℚ) / 4)]⟩, ⟨![((269 : ℚ) / 2), ((2221 : ℚ) / 4)]⟩, ⟨![(-51 : ℚ), ((-301 : ℚ) / 2)]⟩]
def t3P2_pwQK : Fin 4 → TruncSerQ 2 := ![⟨![((2 : ℚ) / 17), ((64 : ℚ) / 289)]⟩, ⟨![((-16 : ℚ) / 17), ((-461 : ℚ) / 289)]⟩, ⟨![((45 : ℚ) / 17), ((1134 : ℚ) / 289)]⟩, ⟨![((-101 : ℚ) / 34), ((-1923 : ℚ) / 578)]⟩]
def t3P2_MQ : Matrix (Fin 4) (Fin 4) (TruncSerQ 2) := ![![⟨![(-5 : ℚ), (-23 : ℚ)]⟩, ⟨![((49 : ℚ) / 2), ((611 : ℚ) / 4)]⟩, ⟨![((703 : ℚ) / 2), ((5831 : ℚ) / 4)]⟩, ⟨![1045, 2575]⟩], ![⟨![28, 125]⟩, ⟨![((-245 : ℚ) / 2), (-776 : ℚ)]⟩, ⟨![(-1810 : ℚ), ((-29585 : ℚ) / 4)]⟩, ⟨![((-11143 : ℚ) / 2), ((-56029 : ℚ) / 4)]⟩], ![⟨![(-44 : ℚ), ((-763 : ℚ) / 4)]⟩, ⟨![((361 : ℚ) / 2), ((2261 : ℚ) / 2)]⟩, ⟨![2726, ((42475 : ℚ) / 4)]⟩, ⟨![((34525 : ℚ) / 4), ((41833 : ℚ) / 2)]⟩], ![⟨![17, ((107 : ℚ) / 2)]⟩, ⟨![(-68 : ℚ), (-349 : ℚ)]⟩, ⟨![(-1037 : ℚ), ((-5579 : ℚ) / 2)]⟩, ⟨![((-6647 : ℚ) / 2), ((-8215 : ℚ) / 2)]⟩]]
def t3P2_rhsQ : Fin 4 → TruncSerQ 2 := ![⟨![((27 : ℚ) / 2), ((287 : ℚ) / 4)]⟩, ⟨![(-72 : ℚ), ((-1495 : ℚ) / 4)]⟩, ⟨![((443 : ℚ) / 4), ((1107 : ℚ) / 2)]⟩, ⟨![((-85 : ℚ) / 2), ((-321 : ℚ) / 2)]⟩]
def t3P2_betaQ : Fin 4 → TruncSerQ 2 := ![⟨![((-1 : ℚ) / 3), ((1 : ℚ) / 3)]⟩, ⟨![((-7 : ℚ) / 9), ((5 : ℚ) / 3)]⟩, ⟨![((2 : ℚ) / 19), ((-14 : ℚ) / 57)]⟩, ⟨![((-1 : ℚ) / 171), ((5 : ℚ) / 57)]⟩]
def t3P2_fAQ : Stage2.V 3 (TruncSerQ 2) := mkV3 ⟨![(-1 : ℚ), 3]⟩ ⟨![(-3 : ℚ), 12]⟩ ⟨![3, 0]⟩ ⟨![4, (-12 : ℚ)]⟩ ⟨![(-1 : ℚ), 1]⟩ ⟨![(-7 : ℚ), 15]⟩ ⟨![0, 0]⟩ ⟨![0, 0]⟩ ⟨![6, (-14 : ℚ)]⟩ ⟨![(-1 : ℚ), 15]⟩
def t3P2Q_mon (m : Stage2.ReducedMon 3) : Fin 4 → TruncSerQ 2 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨![((-5 : ℚ) / 2), ((-23 : ℚ) / 4)]⟩, ⟨![12, ((87 : ℚ) / 4)]⟩, ⟨![((-33 : ℚ) / 2), ((-81 : ℚ) / 4)]⟩, ⟨![6, ((-1 : ℚ) / 2)]⟩]
  | 2, 1, 0 => ![⟨![(-3 : ℚ), (-14 : ℚ)]⟩, ⟨![15, ((137 : ℚ) / 2)]⟩, ⟨![((-43 : ℚ) / 2), (-96 : ℚ)]⟩, ⟨![8, 27]⟩]
  | 2, 0, 1 => ![⟨![((-7 : ℚ) / 2), ((-77 : ℚ) / 4)]⟩, ⟨![19, ((407 : ℚ) / 4)]⟩, ⟨![((-119 : ℚ) / 4), ((-305 : ℚ) / 2)]⟩, ⟨![((23 : ℚ) / 2), ((89 : ℚ) / 2)]⟩]
  | 1, 2, 0 => ![⟨![(-2 : ℚ), (-11 : ℚ)]⟩, ⟨![10, 56]⟩, ⟨![(-14 : ℚ), (-82 : ℚ)]⟩, ⟨![5, 25]⟩]
  | 1, 1, 1 => ![⟨![(-1 : ℚ), (-4 : ℚ)]⟩, ⟨![6, 23]⟩, ⟨![(-10 : ℚ), ((-145 : ℚ) / 4)]⟩, ⟨![4, ((19 : ℚ) / 2)]⟩]
  | 1, 0, 2 => ![⟨![((5 : ℚ) / 2), ((63 : ℚ) / 4)]⟩, ⟨![((-25 : ℚ) / 2), (-80 : ℚ)]⟩, ⟨![((37 : ℚ) / 2), ((233 : ℚ) / 2)]⟩, ⟨![(-7 : ℚ), (-36 : ℚ)]⟩]
  | 0, 3, 0 => ![⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![1, 0]⟩]
  | 0, 2, 1 => ![⟨![2, 11]⟩, ⟨![(-10 : ℚ), (-56 : ℚ)]⟩, ⟨![15, 82]⟩, ⟨![(-6 : ℚ), (-25 : ℚ)]⟩]
  | 0, 1, 2 => ![⟨![5, 22]⟩, ⟨![(-26 : ℚ), ((-229 : ℚ) / 2)]⟩, ⟨![((79 : ℚ) / 2), ((337 : ℚ) / 2)]⟩, ⟨![(-15 : ℚ), (-46 : ℚ)]⟩]
  | 0, 0, 3 => ![⟨![((13 : ℚ) / 2), ((65 : ℚ) / 4)]⟩, ⟨![((-69 : ℚ) / 2), (-87 : ℚ)]⟩, ⟨![((213 : ℚ) / 4), ((513 : ℚ) / 4)]⟩, ⟨![((-41 : ℚ) / 2), (-25 : ℚ)]⟩]
  | _, _, _ => 0
def t3P2Q_x1 : Fin 4 → TruncSerQ 2 := ![⟨![(-17 : ℚ), ((-151 : ℚ) / 2)]⟩, ⟨![((179 : ℚ) / 2), ((1537 : ℚ) / 4)]⟩, ⟨![((-269 : ℚ) / 2), ((-2221 : ℚ) / 4)]⟩, ⟨![51, ((301 : ℚ) / 2)]⟩]
def t3P2Q_y1 : Fin 4 → TruncSerQ 2 := ![⟨![0, 0]⟩, ⟨![1, 0]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩]
def t3P2Q_x2 : Fin 4 → TruncSerQ 2 := ![⟨![(-9 : ℚ), (-39 : ℚ)]⟩, ⟨![46, 192]⟩, ⟨![((-271 : ℚ) / 4), ((-1075 : ℚ) / 4)]⟩, ⟨![((51 : ℚ) / 2), 71]⟩]
def t3P2Q_x3 : Fin 4 → TruncSerQ 2 := ![⟨![((-5 : ℚ) / 2), ((-23 : ℚ) / 4)]⟩, ⟨![12, ((87 : ℚ) / 4)]⟩, ⟨![((-33 : ℚ) / 2), ((-81 : ℚ) / 4)]⟩, ⟨![6, ((-1 : ℚ) / 2)]⟩]
def t3P2Q_y2 : Fin 4 → TruncSerQ 2 := ![⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![1, 0]⟩, ⟨![0, 0]⟩]
def t3P2Q_y3 : Fin 4 → TruncSerQ 2 := ![⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![1, 0]⟩]
def t3P2Q_z2 : Fin 4 → TruncSerQ 2 := ![⟨![14, 54]⟩, ⟨![(-73 : ℚ), ((-563 : ℚ) / 2)]⟩, ⟨![((445 : ℚ) / 4), ((1653 : ℚ) / 4)]⟩, ⟨![((-85 : ℚ) / 2), (-107 : ℚ)]⟩]
def t3P2Q_z3 : Fin 4 → TruncSerQ 2 := ![⟨![((13 : ℚ) / 2), ((65 : ℚ) / 4)]⟩, ⟨![((-69 : ℚ) / 2), (-87 : ℚ)]⟩, ⟨![((213 : ℚ) / 4), ((513 : ℚ) / 4)]⟩, ⟨![((-41 : ℚ) / 2), (-25 : ℚ)]⟩]
def t3P2Q_xy : Fin 4 → TruncSerQ 2 := ![⟨![(-6 : ℚ), (-29 : ℚ)]⟩, ⟨![31, ((295 : ℚ) / 2)]⟩, ⟨![((-91 : ℚ) / 2), ((-857 : ℚ) / 4)]⟩, ⟨![17, ((123 : ℚ) / 2)]⟩]
lemma t3P2Q_pows :
    (quotOne - quotW + ((0 - 1 : ℤ) : TruncSerQ 2) • t3P2_vaQ) = t3P2Q_x1 ∧
    (quotW - ((0 : ℤ) : TruncSerQ 2) • t3P2_vaQ) = t3P2Q_y1 ∧
    quotPow t3P2_pwQK t3P2Q_x1 2 = t3P2Q_x2 ∧ quotPow t3P2_pwQK t3P2Q_x1 3 = t3P2Q_x3 ∧
    quotPow t3P2_pwQK t3P2Q_y1 2 = t3P2Q_y2 ∧ quotPow t3P2_pwQK t3P2Q_y1 3 = t3P2Q_y3 ∧
    quotPow t3P2_pwQK t3P2_vaQ 2 = t3P2Q_z2 ∧ quotPow t3P2_pwQK t3P2_vaQ 3 = t3P2Q_z3 ∧
    quotMul t3P2_pwQK t3P2Q_x1 t3P2Q_y1 = t3P2Q_xy := by
  have hx2 : quotPow t3P2_pwQK t3P2Q_x1 2 = t3P2Q_x2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hy2 : quotPow t3P2_pwQK t3P2Q_y1 2 = t3P2Q_y2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hz2 : quotPow t3P2_pwQK t3P2_vaQ 2 = t3P2Q_z2 := by rw [quotPow_two_occ]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  refine ⟨by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel), hx2,
    by rw [quotPow_three_occ, hx2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hy2,
    by rw [quotPow_three_occ, hy2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel), hz2,
    by rw [quotPow_three_occ, hz2]; funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel),
    by funext k; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)⟩
lemma t3P2Q_hmon_a (i : Fin 4) :
    quotMul t3P2_pwQK t3P2Q_x2 t3P2Q_y1 i = t3P2Q_mon ⟨(2, 1, 0), by decide⟩ i ∧
    quotMul t3P2_pwQK t3P2Q_x2 t3P2_vaQ i = t3P2Q_mon ⟨(2, 0, 1), by decide⟩ i ∧
    quotMul t3P2_pwQK t3P2Q_x1 t3P2Q_y2 i = t3P2Q_mon ⟨(1, 2, 0), by decide⟩ i ∧
    quotMul t3P2_pwQK t3P2Q_xy t3P2_vaQ i = t3P2Q_mon ⟨(1, 1, 1), by decide⟩ i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
lemma t3P2Q_hmon_b (i : Fin 4) :
    quotMul t3P2_pwQK t3P2Q_x1 t3P2Q_z2 i = t3P2Q_mon ⟨(1, 0, 2), by decide⟩ i ∧
    quotMul t3P2_pwQK t3P2Q_y2 t3P2_vaQ i = t3P2Q_mon ⟨(0, 2, 1), by decide⟩ i ∧
    quotMul t3P2_pwQK t3P2Q_y1 t3P2Q_z2 i = t3P2Q_mon ⟨(0, 1, 2), by decide⟩ i := by
  refine ⟨?_, ?_, ?_⟩ <;> (fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
lemma t3P2Q_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ : Fin 4 → TruncSerQ 2 := quotOne - quotW + ((0 - 1 : ℤ) : TruncSerQ 2) • t3P2_vaQ
    let yQ : Fin 4 → TruncSerQ 2 := quotW - ((0 : ℤ) : TruncSerQ 2) • t3P2_vaQ
    quotMul t3P2_pwQK (quotMul t3P2_pwQK (quotPow t3P2_pwQK xQ m.1.1) (quotPow t3P2_pwQK yQ m.1.2.1))
      (quotPow t3P2_pwQK t3P2_vaQ m.1.2.2) i = t3P2Q_mon m i := by
  dsimp only
  rcases t3P2Q_pows with ⟨hxQ, hyQ, hx2, hx3, hy2, hy3, hz2, hz3, hxy⟩
  rw [hxQ, hyQ]
  rcases m with ⟨⟨a, b, c⟩, hm⟩
  rcases reducedMon3_cases ⟨(a, b, c), hm⟩ with h | h | h | h | h | h | h | h | h | h <;>
    (injection h with ha hb; injection hb with hb hc; subst ha; subst hb; subst hc)
  · simp only [hx3, quotPow_zero_occ, quotMul_quotOne]; rfl
  · simp only [hx2, quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne]; exact (t3P2Q_hmon_a i).1
  · simp only [hx2, quotPow_zero_occ, quotMul_quotOne, quotPow_one_occ]; exact (t3P2Q_hmon_a i).2.1
  · simp only [quotPow_one_occ, hy2, quotPow_zero_occ, quotMul_quotOne]; exact (t3P2Q_hmon_a i).2.2.1
  · simp only [quotPow_one_occ, hxy]; exact (t3P2Q_hmon_a i).2.2.2
  · simp only [quotPow_one_occ, quotPow_zero_occ, quotMul_quotOne, hz2]; exact (t3P2Q_hmon_b i).1
  · simp only [quotPow_zero_occ, hy3, quotOne_quotMul (by omega : 0 < 4), quotMul_quotOne]; rfl
  · simp only [quotPow_zero_occ, hy2, quotOne_quotMul (by omega : 0 < 4), quotPow_one_occ]; exact (t3P2Q_hmon_b i).2.1
  · simp only [quotPow_zero_occ, quotPow_one_occ, quotOne_quotMul (by omega : 0 < 4), hz2]; exact (t3P2Q_hmon_b i).2.2
  · simp only [quotPow_zero_occ, quotOne_quotMul (by omega : 0 < 4), hz3]; rfl
def t3P2_fA0Q : Stage2.V 3 ℚ := mkV3 (-1 : ℚ) (-3 : ℚ) 3 4 (-1 : ℚ) (-7 : ℚ) 0 0 6 (-1 : ℚ)
lemma t3P2_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P2_e0) ∈
    Stage2.homSpace 3 (([0].map (RLineF ℚ_[7])).sum + ([(.P1, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [0] (by decide) [(.P1, 2)] (by decide) t3P2_e0 (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 t3P2_e0 1 (by decide) (mkV3 0 0 1 0 0 0 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 t3P2_e0 hfQ (by decide +kernel))
lemma t3P2_hb_R (s : Fin 4) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P2_b s)) ∈
    Stage2.homSpace 3 (([0].map (RLineF ℚ_[7])).sum + ([(.P1, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [0] (by decide) [(.P1, 2)] (by decide) (t3P2_b 0) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3P2_b 0) 1 (by decide) (mkV3 0 0 0 0 1 0 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 (t3P2_b 0) hfQ (by decide +kernel))
  · exact mem_homSpace_occ [0] (by decide) [(.P1, 2)] (by decide) (t3P2_b 1) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3P2_b 1) 1 (by decide) (mkV3 0 0 0 0 (-1) 3 0 0 0 0) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 (t3P2_b 1) hfQ (by decide +kernel))
  · exact mem_homSpace_occ [0] (by decide) [(.P1, 2)] (by decide) (t3P2_b 2) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3P2_b 2) 1 (by decide) (mkV3 0 (-9) (-9) 9 5 3 0 0 9 3) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 (t3P2_b 2) hfQ (by decide +kernel))
  · exact mem_homSpace_occ [0] (by decide) [(.P1, 2)] (by decide) (t3P2_b 3) (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 0 (t3P2_b 3) 1 (by decide) (mkV3 0 9 9 (-9) (-5) (-3) 0 0 (-9) 54) (by decide +kernel)) (fun bk hbk hfQ => by rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 (t3P2_b 3) hfQ (by decide +kernel))
lemma t3P2_disj (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2)) :
    Disjoint (([0].map (RLineF ℚ_[7])).sum + (([(.P1, 2)] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t3P2_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t3_chow_poly_spec .P2 0 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E ([0] : List (Fin 4)) ([(.P1, 2)] : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; rcases List.mem_singleton.mp hl with rfl
      exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 0 0 3 1 one_ne_zero goldLine_Q7_eq_smul_0 (by simpa using t3ChowW_ne_zero_of_mod7 .P2 m 0 1 3 (by decide +kernel))).symm
    · intro bk hbk; rcases List.mem_singleton.mp hbk with rfl
      exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P2 .P1 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P2 .P4 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P6 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P2 .P6 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V3 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P2 .V3 m m' 0 (by decide +kernel))
lemma t3P2_pwqv_q :
    (∀ i, toTruncSerQ7Hom 2 (t3PwPS .P2 0 i) = truncSerQToQ7 2 (t3P2_pwQ i)) ∧ (∀ i, toTruncSerQ7Hom 2 (t3QvPS .P2 0 i) = truncSerQToQ7 2 (t3P2_qvQ i)) := by
  let xL : TruncSerQ 2 := ⟨![1, 0]⟩
  let yL : TruncSerQ 2 := ⟨![1, 1]⟩
  let zL : TruncSerQ 2 := ⟨![0, (-1 : ℚ)]⟩
  have hcL : toTruncSerQ7Hom 2 (diskSpec .P2).xPS = truncSerQToQ7 2 xL ∧ toTruncSerQ7Hom 2 (diskSpec .P2).yPS = truncSerQToQ7 2 yL ∧ toTruncSerQ7Hom 2 (diskSpec .P2).zPS = truncSerQToQ7 2 zL := by
    have hc0 : toTruncSerQ7Hom 2 (diskSpec .P2).xPS = truncSerQToQ7 2 (TruncSerQ.trunc (by decide : 2 ≤ 6) 1) ∧ toTruncSerQ7Hom 2 (diskSpec .P2).yPS = truncSerQToQ7 2 (TruncSerQ.trunc (by decide : 2 ≤ 6) (TruncSerQ.lin 6 1)) ∧ toTruncSerQ7Hom 2 (diskSpec .P2).zPS = truncSerQToQ7 2 (TruncSerQ.trunc (by decide : 2 ≤ 6) wQ6_P2) := ⟨toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P2_6.1, toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1, toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2⟩
    exact ⟨hc0.1.trans (congrArg (truncSerQToQ7 2) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.1.trans (congrArg (truncSerQToQ7 2) (by apply truncSerQ_eq_of_coeff; decide +kernel)), hc0.2.2.trans (congrArg (truncSerQToQ7 2) (by apply truncSerQ_eq_of_coeff; decide +kernel))⟩
  have hQ_x2 : (xL : TruncSerQ 2) ^ 2 = ⟨![1, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x3 : (xL : TruncSerQ 2) ^ 3 = ⟨![1, 0]⟩ := by rw [pow_succ, hQ_x2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x4 : (xL : TruncSerQ 2) ^ 4 = ⟨![1, 0]⟩ := by rw [pow_succ, hQ_x3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_x5 : (xL : TruncSerQ 2) ^ 5 = ⟨![1, 0]⟩ := by rw [pow_succ, hQ_x4]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y2 : (yL : TruncSerQ 2) ^ 2 = ⟨![1, 2]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y3 : (yL : TruncSerQ 2) ^ 3 = ⟨![1, 3]⟩ := by rw [pow_succ, hQ_y2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y4 : (yL : TruncSerQ 2) ^ 4 = ⟨![1, 4]⟩ := by rw [pow_succ, hQ_y3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_y5 : (yL : TruncSerQ 2) ^ 5 = ⟨![1, 5]⟩ := by rw [pow_succ, hQ_y4]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z2 : (zL : TruncSerQ 2) ^ 2 = ⟨![0, 0]⟩ := by apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z3 : (zL : TruncSerQ 2) ^ 3 = ⟨![0, 0]⟩ := by rw [pow_succ, hQ_z2]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z4 : (zL : TruncSerQ 2) ^ 4 = ⟨![0, 0]⟩ := by rw [pow_succ, hQ_z3]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_z5 : (zL : TruncSerQ 2) ^ 5 = ⟨![0, 0]⟩ := by rw [pow_succ, hQ_z4]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hQ_mon5 : ∀ k : Fin 18, qcMon5Val (xL : TruncSerQ 2) yL zL k = (![⟨![1, 0]⟩, ⟨![1, 1]⟩, ⟨![1, 2]⟩, ⟨![1, 3]⟩, ⟨![0, (-1 : ℚ)]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![1, 4]⟩, ⟨![0, (-1 : ℚ)]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![1, 5]⟩, ⟨![0, (-1 : ℚ)]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩, ⟨![0, 0]⟩] : Fin 18 → TruncSerQ 2) k := fun k => by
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
  have hQ_den : qcEvalDeg5 (qcT3CwVec 0) (xL : TruncSerQ 2) yL zL = ⟨![2516, 19982]⟩ := by
    dsimp only [qcEvalDeg5]; simp only [hQ_mon5, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel
  exact toTruncSerQ7_t3PwQv_mul .P2 0 xL yL zL t3P2_gQ hcL (by intro k; rw [hQ_den]; dsimp only [qcEvalDeg5]; simp only [hQ_mon5, truncSerQ_intCast]; fin_cases k <;> (apply truncSerQ_eq_of_coeff; decide +kernel)) t3P2_pwQ t3P2_qvQ (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; apply truncSerQ_eq_of_coeff; decide +kernel)
def t3P2_qm_Qfull : Matrix (Fin 4) (Fin 4) (TruncSerQ 2) := ![![⟨![((-16 : ℚ) / 17), ((-461 : ℚ) / 289)]⟩, ⟨![((-8 : ℚ) / 17), ((-256 : ℚ) / 289)]⟩, ⟨![((-101 : ℚ) / 289), ((-5155 : ℚ) / 4913)]⟩, ⟨![((-4081 : ℚ) / 9826), ((-182407 : ℚ) / 83521)]⟩], ![⟨![((90 : ℚ) / 17), ((2268 : ℚ) / 289)]⟩, ⟨![((48 : ℚ) / 17), ((1383 : ℚ) / 289)]⟩, ⟨![((672 : ℚ) / 289), ((68625 : ℚ) / 9826)]⟩, ⟨![((14607 : ℚ) / 4913), ((5278353 : ℚ) / 334084)]⟩], ![⟨![((-303 : ℚ) / 34), ((-5769 : ℚ) / 578)]⟩, ⟨![((-90 : ℚ) / 17), ((-2268 : ℚ) / 289)]⟩, ⟨![((-2913 : ℚ) / 578), ((-154047 : ℚ) / 9826)]⟩, ⟨![((-137949 : ℚ) / 19652), ((-6417297 : ℚ) / 167042)]⟩], ![⟨![4, 0]⟩, ⟨![((101 : ℚ) / 34), ((1923 : ℚ) / 578)]⟩, ⟨![((4081 : ℚ) / 1156), ((117111 : ℚ) / 9826)]⟩, ⟨![((214097 : ℚ) / 39304), ((21028989 : ℚ) / 668168)]⟩]]
def t3P2_adj_Qfull : Matrix (Fin 4) (Fin 4) (TruncSerQ 2) := ![![⟨![((-171531 : ℚ) / 5679428), ((-1643940 : ℚ) / 24137569)]⟩, ⟨![((-15309 : ℚ) / 1419857), ((-1287009 : ℚ) / 48275138)]⟩, ⟨![((-10827 : ℚ) / 2839714), ((-244980 : ℚ) / 24137569)]⟩, ⟨![((-1890 : ℚ) / 1419857), ((-90648 : ℚ) / 24137569)]⟩], ![⟨![((1790613 : ℚ) / 11358856), ((63830601 : ℚ) / 193100552)]⟩, ⟨![((318357 : ℚ) / 5679428), ((6227433 : ℚ) / 48275138)]⟩, ⟨![((1647 : ℚ) / 83521), ((277245 : ℚ) / 5679428)]⟩, ⟨![((19413 : ℚ) / 2839714), ((432009 : ℚ) / 24137569)]⟩], ![⟨![((-681075 : ℚ) / 2839714), ((-85030083 : ℚ) / 193100552)]⟩, ⟨![((-965007 : ℚ) / 11358856), ((-33261993 : ℚ) / 193100552)]⟩, ⟨![((-84429 : ℚ) / 2839714), ((-1570068 : ℚ) / 24137569)]⟩, ⟨![((-14526 : ℚ) / 1419857), ((-2288475 : ℚ) / 96550276)]⟩], ![⟨![((15309 : ℚ) / 167042), ((307233 : ℚ) / 5679428)]⟩, ⟨![((10827 : ℚ) / 334084), ((35874 : ℚ) / 1419857)]⟩, ⟨![((945 : ℚ) / 83521), ((15084 : ℚ) / 1419857)]⟩, ⟨![((324 : ℚ) / 83521), ((11799 : ℚ) / 2839714)]⟩]]
lemma t3P2_chow_Qfull :
    ∀ i, TruncSerQ.divXPow 0 (quotMulMat t3P2_pwQ (quotDeriv t3P2_pwQ)).det * t3P2_vaQ i = TruncSerQ.divXPow 0 (quotAdj t3P2_pwQ (quotDeriv t3P2_pwQ) t3P2_qvQ i) := by
  have hQM_Qfull : quotMulMat t3P2_pwQ (quotDeriv t3P2_pwQ) = t3P2_qm_Qfull := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hAdj_Qfull : t3P2_qm_Qfull.adjugate = t3P2_adj_Qfull := by
    apply Matrix.ext; intro i j; rw [adj4_fast]; fin_cases i <;> fin_cases j <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  have hDet_Qfull : t3P2_qm_Qfull.det = (t3P2_qm_Qfull * t3P2_adj_Qfull) 0 0 := by
    rw [← hAdj_Qfull, Matrix.mul_adjugate]; simp
  have hdivD_Qfull : TruncSerQ.divXPow 0 t3P2_qm_Qfull.det = (⟨![((-243 : ℚ) / 96550276), ((2835 : ℚ) / 820677346)]⟩ : TruncSerQ 2) := by
    rw [hDet_Qfull]; apply truncSerQ_eq_of_coeff; decide +kernel
  have hdivR_Qfull : ∀ i : Fin 4, TruncSerQ.divXPow 0 (t3P2_adj_Qfull.mulVec t3P2_qvQ i) = (![⟨![((-2187 : ℚ) / 48275138), ((-419661 : ℚ) / 3282709384)]⟩, ⟨![((43983 : ℚ) / 193100552), ((4296807 : ℚ) / 6565418768)]⟩, ⟨![((-65367 : ℚ) / 193100552), ((-6124491 : ℚ) / 6565418768)]⟩, ⟨![((729 : ℚ) / 5679428), ((39123 : ℚ) / 193100552)]⟩] : Fin 4 → TruncSerQ 2) i := fun i => by
    fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
  intro i; unfold quotAdj; rw [hQM_Qfull, hAdj_Qfull, hdivD_Qfull, hdivR_Qfull i]; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)
theorem t3P2_cert :
    ∃ (vA : Fin 4 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 0 (t3PwPS .P2 0) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P2_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P2 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P2_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P2_b s)) hM_det)) (t3P2_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P2 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P2_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P2_b s)) hM_det)) (t3P2_B3 j)))) ≠ 0),
      let fA := chowMovingF 0 (t3PwPS .P2 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P2_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P2_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t3P2_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t3P2_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t3P2_B3 j) (m0 j) (h0 j) (h1 j)) = t3P2_s5 j) ∧
      (∀ e, toTruncSerQ7Hom 2 (fA e) = truncSerQToQ7 2 (t3P2_fAQ e)) ∧
      (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P2_fA0Q) ∧
      (∀ (E0 : Stage2.Div ℚ_[7]), IsChowWDiv 4 E0 (qcT3DenW (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2) (fun a b c => qcT3ChowW a b c (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2) → let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA); ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q = ([0].map (RLineF ℚ_[7])).sum + ([(.P1, (2 : ℤ))].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum + E0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t3P2_B3 j) (m0 j))) 1) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2) (fun a b c => qcT3ChowW a b c (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t3P2_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3P2_m4 j) (t3P2_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P2 m).1.support (subD0Q7 4 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P2 m) (subD0Q7 4 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) / (((diskParam .P2 m).1 : ℚ_[7]) + (diskParam .P2 m).2.1 + (diskParam .P2 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + (([0].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P2 m) baseOffsetQ7 + ([0].map (fun l => h7LocQ7 (ptDiv0Q7 .P2 m) (rlineWDiv l))).sum - ([(.P1, (2 : ℤ))].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 (t3P2_B3 j)) + h7LocQ7 (ptDiv0Q7 .P2 m) ⟨tinyDiv [(t3P2_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases toModSer5_t3PwQv .P2 0 t3P2_g5 t3P2_invD5 (by decide +kernel) (by intro k; fin_cases k <;> decide +kernel) t3P2_pw5 t3P2_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hPw5, hQv5⟩
  rcases certify_chowVA0 (t3PwPS .P2 0) (t3QvPS .P2 0) t3P2_pw5 t3P2_qv5 t3P2_invDisc5 t3P2_va5 hPw5 hQv5 (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hD_u, hVA5, hVA_all⟩
  let vA := chowVA 0 (t3PwPS .P2 0) (t3QvPS .P2 0) (fun _ h => by omega) hD_u (fun _ _ h => by omega)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P2 0 (t3PwPS .P2 0) vA t3P2_pw5 t3P2_va5 hPw5 hVA5
    (fun m _ => ⟨(hVA_all m).1, fun _ _ => trivial⟩) (t3QvPS .P2 0) (fun m _ => (hVA_all m).2) [0] [(.P1, 2)] t3P2_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t3P2_e0 t3P2_b t3P2_he0_R t3P2_hb_R t3P2_M5 t3P2_rhs5 t3P2_beta5 t3P2_fA5
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P2_mon t3P2_hmon]; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P2_mon t3P2_hmon]; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t3P2_M5 t3P2_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(3, 0, 0), by decide⟩, by decide⟩
    t3P2_m4 t3P2_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [0] [(.P1, 2)] (t3P2_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  rcases t3P2_pwqv_q with ⟨hPwQ_full, hQvQ_full⟩
  have hVAQ : ∀ i, toTruncSerQ7Hom 2 (vA i) = truncSerQToQ7 2 (t3P2_vaQ i) :=
    toTruncSerQ7_chowVA (t3PwPS .P2 0) (t3QvPS .P2 0) _ hD_u _ t3P2_pwQ t3P2_qvQ hPwQ_full hQvQ_full t3P2_vaQ t3P2_chow_Qfull
  have hPwQK : ∀ i, toTruncSerQ7Hom 2 (t3PwPS .P2 0 i) = truncSerQToQ7 2 (t3P2_pwQK i) := fun i => by
    exact (hPwQ_full i).trans (congrArg (truncSerQToQ7 2) (by fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)))
  have hfAQ := toTruncSerQ7_chowMovingF 0 (t3PwPS .P2 0) vA t3P2_e0 t3P2_b hM_det t3P2_pwQK t3P2_vaQ hPwQK hVAQ t3P2_MQ t3P2_rhsQ t3P2_betaQ t3P2_fAQ
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t3P2Q_mon t3P2Q_hmon]; fin_cases i <;> fin_cases j <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon_R _ _ _ _ _ t3P2Q_mon t3P2Q_hmon]; fin_cases i <;> (simp only [Stage2.mapV, eq_intCast, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (by funext i; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel)) (by intro e; apply truncSerQ_eq_of_coeff; intro j; simp only [truncSerQ_intCast]; clear * - e j; revert e j; decide +kernel)
  have hfA0_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P2 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P2_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P2_b s)) hM_det)) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P2_fA0Q := by
    funext e; have h := congrArg (fun s : TruncSerQ7 2 => s.coeff ⟨0, by decide⟩) (hfAQ e)
    change ((PowerSeries.coeff 0 _ : ℤ_[7]) : ℚ_[7]) = ((t3P2_fAQ e).coeff ⟨0, by decide⟩ : ℚ_[7]) at h
    change ((PowerSeries.constantCoeff _ : ℤ_[7]) : ℚ_[7]) = (t3P2_fA0Q e : ℚ_[7])
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, h]; congr 1; clear * - e; revert e; decide +kernel
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, hfAQ, hfA0_rat, (fun E0 hE0 => divHom_chowMovingF_at_zero (by omega) (by omega) 0 (t3PwPS .P2 0) (t3QvPS .P2 0) vA (hVA_all 0) [0] [(.P1, 2)] t3P2_B3 (by decide) (by decide) t3P2_e0 t3P2_b t3P2_he0_R t3P2_hb_R hM_det m0 t3P2_fA5 hfA5 ⟨⟨(3, 0, 0), by decide⟩, by decide⟩ h0 h1 (fun j m' => notMem_R_eff_pt [0] [(.P1, 2)] (t3P2_B3 j) m' (by fin_cases j <;> decide)) E0 _ _ hE0 (t3_chow_poly_spec .P2 0 0) (t3P2_disj 0 E0 hE0).1 (t3P2_disj 0 E0 hE0).2), (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t3_chow_poly_spec .P2 0 m) (t3P2_disj m E hE).1 (t3P2_disj m E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩

/-! ## Occupied Disk `P3` (`H₁` and `H₂` mod `49`, `N = 1`, `g₁ = 4 mod 7`) -/
/-! ### Moving Cubic `t2P3` (`T2` on `P3`, `r=0, M=5, lam=0, rlines=[0, 3], fix=[], B3=['P5', 'V0', 'V3']`) -/
def t2P3_e0 : Stage2.V 3 ℤ := mkV3 0 (-1) (-3) (-1) (-1) 6 0 0 0 0
def t2P3_b : Fin 3 → Stage2.V 3 ℤ := ![
  mkV3 9 27 (-27) (-56) (-72) 0 (-2) 13 0 0,
  mkV3 3 9 (-9) (-23) (-37) 0 (-5) 0 26 0,
  mkV3 21 50 (-102) (-148) (-220) 0 (-9) 0 0 156]
def t2P3_invD5 : ModSer5 := ⟨7643, 9688, 5575, 16304, 1696⟩
def t2P3_pw5 : Fin 3 → ModSer5 := ![⟨4943, 9247, 16418, 1718, 14937⟩, ⟨3956, 11746, 8513, 11632, 14445⟩, ⟨9884, 700, 2212, 4916, 6837⟩]
def t2P3_qv5 : Fin 3 → ModSer5 := ![⟨989, 465, 7824, 5487, 14375⟩, ⟨13840, 13434, 11931, 10877, 10863⟩, ⟨8898, 2953, 13097, 369, 4726⟩]
def t2P3_invDisc5 : ModSer5 := ⟨16728, 2205, 14298, 13830, 658⟩
def t2P3_va5 : Fin 3 → ModSer5 := ![⟨6, 4185, 6339, 3616, 13459⟩, ⟨8385, 8457, 8295, 1214, 3801⟩, ⟨8412, 4185, 1058, 13704, 11896⟩]
def t2P3_M5 : Matrix (Fin 3) (Fin 3) ModSer5 := ![![⟨39, 8393, 13732, 10162, 3721⟩, ⟨52, 13750, 8059, 10165, 11561⟩, ⟨8800, 16532, 13091, 3520, 16685⟩], ![⟨16657, 12612, 14498, 4231, 16800⟩, ⟨16627, 1266, 9111, 1209, 883⟩, ⟨15417, 7696, 10323, 11026, 8131⟩], ![⟨4274, 12672, 5228, 10078, 15946⟩, ⟨12690, 6618, 6004, 11941, 13660⟩, ⟨668, 3764, 10039, 9099, 2204⟩]]
def t2P3_invM7 : Matrix (Fin 3) (Fin 3) (ZMod 7) := ![![3, 6, 0], ![0, 5, 2], ![3, 3, 1]]
def t2P3_rhs5 : Fin 3 → ModSer5 := ![⟨8394, 9911, 4914, 9855, 4136⟩, ⟨31, 16234, 3980, 1301, 9441⟩, ⟨4187, 14543, 75, 16056, 8046⟩]
def t2P3_beta5 : Fin 3 → ModSer5 := ![⟨2198, 10760, 7870, 13294, 10183⟩, ⟨8662, 6881, 3700, 7303, 7619⟩, ⟨13187, 2437, 16259, 13540, 13424⟩]
def t2P3_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨3362, 590, 3194, 5720, 9847⟩ ⟨6724, 3703, 16706, 9210, 6292⟩ ⟨13442, 4029, 11790, 9411, 1554⟩ ⟨11761, 4570, 9073, 8065, 7304⟩ ⟨15123, 14401, 5265, 12378, 14900⟩ ⟨6, 0, 0, 0, 0⟩ ⟨1681, 6177, 4306, 16721, 5600⟩ ⟨11767, 5424, 1468, 4752, 14730⟩ ⟨6721, 10836, 12165, 5001, 13217⟩ ⟨6718, 10418, 15354, 11365, 10076⟩
def t2P3_B3 : Fin 3 → Disk11 := ![.P5, .V0, .V3]
def t2P3_m4 : Fin 3 → ℕ := ![0, 1501, 1751]
def t2P3_s5 : Fin 3 → ModSer5 := ![⟨0, 16780, 15665, 9369, 7014⟩, ⟨0, 10989, 14015, 1255, 16362⟩, ⟨0, 4968, 7544, 3114, 6278⟩]
def t2P3_pwQ : Fin 3 → TruncSerQ 1 := ![⟨![((-4 : ℚ) / 17)]⟩, ⟨![((24 : ℚ) / 17)]⟩, ⟨![((-42 : ℚ) / 17)]⟩]
def t2P3_qvQ : Fin 3 → TruncSerQ 1 := ![⟨![((6 : ℚ) / 17)]⟩, ⟨![((-18 : ℚ) / 17)]⟩, ⟨![((3 : ℚ) / 17)]⟩]
def t2P3_vaQ : Fin 3 → TruncSerQ 1 := ![⟨![6]⟩, ⟨![((-37 : ℚ) / 2)]⟩, ⟨![((17 : ℚ) / 2)]⟩]
def t2P3_fA0Q : Stage2.V 3 ℚ := mkV3 ((3 : ℚ) / 5) ((6 : ℚ) / 5) ((-18 : ℚ) / 5) ((-39 : ℚ) / 10) ((-33 : ℚ) / 10) 6 ((3 : ℚ) / 10) ((21 : ℚ) / 10) ((-9 : ℚ) / 5) ((-24 : ℚ) / 5)
lemma t2P3_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P3_e0) ∈
    Stage2.homSpace 3 (([0, 3].map (RLineF ℚ_[7])).sum + (([] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [0, 3] (by decide) [] (by decide) t2P3_e0 (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl; exact RLine_mul_eq_of_int 0 t2P3_e0 1 (by decide) (mkV3 0 0 (-1) 0 (-1) 2 0 0 0 0) (by decide +kernel); rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 t2P3_e0 1 (by decide) (mkV3 0 (-1) (-3) 0 1 3 0 0 0 0) (by decide +kernel)) (fun bk hbk _ => by simp at hbk)
lemma t2P3_hb_R (s : Fin 3) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P3_b s)) ∈
    Stage2.homSpace 3 (([0, 3].map (RLineF ℚ_[7])).sum + (([] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [0, 3] (by decide) [] (by decide) (t2P3_b 0) (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl; exact RLine_mul_eq_of_int 0 (t2P3_b 0) 1 (by decide) (mkV3 0 9 0 (-9) (-29) (-3) 0 (-2) 10 (-3)) (by decide +kernel); rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t2P3_b 0) 1 (by decide) (mkV3 9 18 (-54) (-38) (-9) 27 0 2 (-45) 18) (by decide +kernel)) (fun bk hbk _ => by simp at hbk)
  · exact mem_homSpace_occ [0, 3] (by decide) [] (by decide) (t2P3_b 1) (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl; exact RLine_mul_eq_of_int 0 (t2P3_b 1) 1 (by decide) (mkV3 0 3 0 (-3) (-14) (-1) 0 (-5) 12 (-1)) (by decide +kernel); rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t2P3_b 1) 1 (by decide) (mkV3 3 6 (-18) (-17) (-16) 9 0 5 (-2) 6) (by decide +kernel)) (fun bk hbk _ => by simp at hbk)
  · exact mem_homSpace_occ [0, 3] (by decide) [] (by decide) (t2P3_b 2) (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl; exact RLine_mul_eq_of_int 0 (t2P3_b 2) 1 (by decide) (mkV3 0 21 (-13) (-21) (-85) (-7) 0 (-9) 6 45) (by decide +kernel); rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 3 (t2P3_b 2) 1 (by decide) (mkV3 21 29 (-165) (-93) (-47) 24 0 9 (-66) 120) (by decide +kernel)) (fun bk hbk _ => by simp at hbk)
lemma t2P3_disj (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 3 E (t2DenW (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2)) :
    Disjoint (([0, 3].map (RLineF ℚ_[7])).sum + ((([] : List (Disk11 × ℤ)) : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t2P3_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT2ChowW (-t) 1 c (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t2_chow_poly_spec .P3 0 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E ([0, 3] : List (Fin 4)) (([] : List (Disk11 × ℤ)) : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; rcases List.mem_cons.mp hl with rfl | hl
      · exact (hE.disjoint_RLineF_of_chowW_ne_zero hpoly 0 0 3 1 one_ne_zero goldLine_Q7_eq_smul_0 (by simpa using t2ChowW_ne_zero_of_mod7 .P3 m 0 1 3 (by decide +kernel))).symm
      · rcases List.mem_singleton.mp hl with rfl
        exact (hE.disjoint_RLineF3_of_chowW_ne_zero hpoly (qcT2ChowW_poly_b_occ _ _ _) (qcT2ChowW_homog_occ _ _ _) (by simpa using t2ChowW_ne_zero_of_mod7 .P3 m 1 0 (-3) (by decide +kernel))).symm
    · intro bk hbk; simp at hbk
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P3 .P5 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V0 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P3 .V0 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V3 m' (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P3 .V3 m m' 0 (by decide +kernel))
theorem t2P3_cert :
    ∃ (vA : Fin 3 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 0 (t2PwPS .P3 0) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P3_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t2PwPS .P3 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P3_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P3_b s)) hM_det)) (t2P3_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t2PwPS .P3 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P3_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P3_b s)) hM_det)) (t2P3_B3 j)))) ≠ 0),
      let fA := chowMovingF 0 (t2PwPS .P3 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P3_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P3_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t2P3_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t2P3_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t2P3_B3 j) (m0 j) (h0 j) (h1 j)) = t2P3_s5 j) ∧
      (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P3_fA0Q) ∧
      (∀ (E0 : Stage2.Div ℚ_[7]), IsChowWDiv 3 E0 (t2DenW (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2) (fun a b c => qcT2ChowW a b c (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2) → let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA); ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q = ([0, 3].map (RLineF ℚ_[7])).sum + (([] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum + E0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t2P3_B3 j) (m0 j))) 1) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 3 E (t2DenW (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2) (fun a b c => qcT2ChowW a b c (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t2P3_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2P3_m4 j) (t2P3_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P3 m).1.support (subD0Q7 3 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P3 m) (subD0Q7 3 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) : ℚ_[7]) / (((diskParam .P3 m).1 : ℚ_[7]) + (diskParam .P3 m).2.1 + (diskParam .P3 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + (([0, 3].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P3 m) baseOffsetQ7 + ([0, 3].map (fun l => h7LocQ7 (ptDiv0Q7 .P3 m) (rlineWDiv l))).sum - (([] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 (t2P3_B3 j)) + h7LocQ7 (ptDiv0Q7 .P3 m) ⟨tinyDiv [(t2P3_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases toModSer5_t2PwQv .P3 0 t2P3_invD5 (by decide +kernel) t2P3_pw5 t2P3_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hPw5, hQv5⟩
  rcases certify_chowVA0 (t2PwPS .P3 0) (t2QvPS .P3 0) t2P3_pw5 t2P3_qv5 t2P3_invDisc5 t2P3_va5 hPw5 hQv5 (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hD_u, hVA5, hVA_all⟩
  let vA := chowVA 0 (t2PwPS .P3 0) (t2QvPS .P3 0) (fun _ h => by omega) hD_u (fun _ _ h => by omega)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P3 0 (t2PwPS .P3 0) vA t2P3_pw5 t2P3_va5 hPw5 hVA5
    (fun m _ => ⟨(hVA_all m).1, fun _ _ => trivial⟩) (t2QvPS .P3 0) (fun m _ => (hVA_all m).2) [0, 3] ([] : List (Disk11 × ℤ)) t2P3_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t2P3_e0 t2P3_b t2P3_he0_R t2P3_hb_R t2P3_M5 t2P3_rhs5 t2P3_beta5 t2P3_fA5
    (by dsimp only; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t2P3_M5 t2P3_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(3, 0, 0), by decide⟩, by decide⟩
    t2P3_m4 t2P3_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt [0, 3] ([] : List (Disk11 × ℤ)) (t2P3_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  rcases toTruncSerQ7_t2PwQv_mul .P3 0 (TruncSerQ.trunc (by decide : 1 ≤ 3) 1) (TruncSerQ.trunc (by decide : 1 ≤ 3) (TruncSerQ.lin 3 0)) (TruncSerQ.trunc (by decide : 1 ≤ 3) wQ3_P3) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.2.2⟩ t2P3_pwQ t2P3_qvQ (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel) with ⟨hPwQ_full, hQvQ_full⟩
  have hVAQ : ∀ i, toTruncSerQ7Hom 1 (vA i) = truncSerQToQ7 1 (t2P3_vaQ i) :=
    toTruncSerQ7_chowVA (t2PwPS .P3 0) (t2QvPS .P3 0) _ hD_u _ t2P3_pwQ t2P3_qvQ hPwQ_full hQvQ_full t2P3_vaQ (by intro i; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
  have hfA0_rat := chowMovingF_const_eq_rat 0 (t2PwPS .P3 0) vA t2P3_e0 t2P3_b hM_det (fun i => (t2P3_pwQ i).coeff ⟨0, by omega⟩) (fun i => (t2P3_vaQ i).coeff ⟨0, by omega⟩) (![((21 : ℚ) / 130), ((-9 : ℚ) / 130), ((-2 : ℚ) / 65)]) t2P3_fA0Q
    (fun i => by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hPwQ_full i))
    (fun i => by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hVAQ i))
    (by dsimp only; funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, hfA0_rat, (fun E0 hE0 => divHom_chowMovingF_at_zero (by omega) (by omega) 0 (t2PwPS .P3 0) (t2QvPS .P3 0) vA (hVA_all 0) [0, 3] ([] : List (Disk11 × ℤ)) t2P3_B3 (by decide) (by decide) t2P3_e0 t2P3_b t2P3_he0_R t2P3_hb_R hM_det m0 t2P3_fA5 hfA5 ⟨⟨(3, 0, 0), by decide⟩, by decide⟩ h0 h1 (fun j m' => notMem_R_eff_pt [0, 3] ([] : List (Disk11 × ℤ)) (t2P3_B3 j) m' (by fin_cases j <;> decide)) E0 _ _ hE0 (t2_chow_poly_spec .P3 0 0) (t2P3_disj 0 E0 hE0).1 (t2P3_disj 0 E0 hE0).2), (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t2_chow_poly_spec .P3 0 m) (t2P3_disj m E hE).1 (t2P3_disj m E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩
/-! ### Moving Cubic `t3P3` (`T3` on `P3`, `r=0, M=5, lam=0, rlines=[], fix=[('P1', 2), ('P5', 3)], B3=['V0', 'V1', 'V3']`) -/
def t3P3_e0 : Stage2.V 3 ℤ := mkV3 592 (-112) (-729) 25 0 0 0 0 0 0
def t3P3_b : Fin 4 → Stage2.V 3 ℤ := ![
  mkV3 (-151) 11 187 0 25 0 0 0 0 0,
  mkV3 53 (-8) (-86) 0 0 25 0 0 0 0,
  mkV3 (-66) 11 82 0 0 0 0 0 5 0,
  mkV3 134 (-24) (-183) 0 0 0 0 0 0 25]
def t3P3_invD5 : ModSer5 := ⟨2734, 7525, 7497, 16017, 12379⟩
def t3P3_g5 : Fin 15 → ModSer5 := ![⟨1, 0, 0, 0, 0⟩, ⟨9300, 6412, 15087, 12538, 6765⟩, ⟨1448, 6297, 10435, 8492, 6744⟩, ⟨14010, 2928, 13190, 9340, 7084⟩, ⟨14059, 15713, 190, 5727, 7132⟩, ⟨5853, 14812, 4748, 11805, 2090⟩, ⟨12097, 1711, 12300, 10054, 12725⟩, ⟨1043, 14146, 13442, 15497, 10911⟩, ⟨6502, 8880, 5684, 2517, 15248⟩, ⟨15409, 6788, 7360, 12599, 4728⟩, ⟨5484, 12793, 13139, 7185, 1620⟩, ⟨9753, 1092, 7155, 13274, 7412⟩, ⟨3018, 2214, 10716, 12899, 5795⟩, ⟨13875, 3512, 7061, 1704, 6969⟩, ⟨5312, 11008, 2210, 12905, 14669⟩]
def t3P3_pw5 : Fin 4 → ModSer5 := ![⟨5312, 11008, 2210, 12905, 14669⟩, ⟨13789, 14593, 6091, 3908, 11012⟩, ⟨15409, 6788, 7360, 12599, 4728⟩, ⟨10954, 1995, 12059, 5002, 14717⟩]
def t3P3_qv5 : Fin 4 → ModSer5 := ![⟨2932, 13295, 9746, 15103, 9838⟩, ⟨5484, 12793, 13139, 7185, 1620⟩, ⟨4710, 15096, 4507, 6753, 4082⟩, ⟨9300, 6412, 15087, 12538, 6765⟩]
def t3P3_invDisc5 : ModSer5 := ⟨708, 15290, 1784, 9460, 7794⟩
def t3P3_va5 : Fin 4 → ModSer5 := ![⟨9488, 265, 9615, 6857, 4006⟩, ⟨3816, 4277, 4362, 10151, 16664⟩, ⟨11736, 9932, 11273, 4914, 8242⟩, ⟨4062, 3551, 13502, 82, 6804⟩]
def t3P3_M5 : Matrix (Fin 4) (Fin 4) ModSer5 := ![![⟨6171, 6085, 13643, 10745, 1105⟩, ⟨12006, 1308, 13704, 2664, 11095⟩, ⟨6790, 4463, 10946, 13463, 6745⟩, ⟨14113, 1353, 10632, 3062, 15363⟩], ![⟨10219, 2912, 6954, 6847, 11226⟩, ⟨7258, 13919, 11248, 1946, 4786⟩, ⟨2636, 14637, 7509, 4830, 13720⟩, ⟨15497, 6524, 3152, 16602, 4614⟩], ![⟨3635, 4575, 15029, 9637, 13849⟩, ⟨16575, 16675, 8257, 15179, 13099⟩, ⟨14986, 176, 10718, 1010, 7937⟩, ⟨5704, 10577, 12629, 2300, 9246⟩], ![⟨11508, 15233, 1649, 6910, 5000⟩, ⟨919, 15831, 6621, 3294, 13480⟩, ⟨938, 14471, 16369, 11986, 8898⟩, ⟨2170, 4611, 10904, 8315, 5620⟩]]
def t3P3_invM7 : Matrix (Fin 4) (Fin 4) (ZMod 7) := ![![2, 6, 3, 0], ![0, 0, 0, 4], ![4, 1, 3, 0], ![0, 4, 2, 3]]
def t3P3_rhs5 : Fin 4 → ModSer5 := ![⟨9001, 15642, 761, 11218, 14049⟩, ⟨10199, 7236, 3745, 1502, 2541⟩, ⟨15106, 16035, 12775, 15737, 7143⟩, ⟨15380, 15120, 912, 14298, 13721⟩]
def t3P3_beta5 : Fin 4 → ModSer5 := ![⟨7663, 8231, 7352, 3440, 3312⟩, ⟨13731, 12880, 12351, 16252, 7070⟩, ⟨9117, 6889, 9135, 8774, 1471⟩, ⟨15578, 1461, 48, 6103, 1246⟩]
def t3P3_fA5 : Stage2.V 3 ModSer5 := mkV3 ⟨14918, 4402, 6814, 9196, 11704⟩ ⟨3274, 11409, 14169, 9129, 16570⟩ ⟨13783, 6351, 10890, 7910, 4770⟩ ⟨25, 0, 0, 0, 0⟩ ⟨6698, 4091, 15730, 1965, 15572⟩ ⟨7135, 2667, 6249, 2932, 8680⟩ ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ ⟨11971, 831, 12061, 10256, 7355⟩ ⟨2889, 2911, 1200, 1312, 14343⟩
def t3P3_B3 : Fin 3 → Disk11 := ![.V0, .V1, .V3]
def t3P3_m4 : Fin 3 → ℕ := ![634, 949, 62]
def t3P3_s5 : Fin 3 → ModSer5 := ![⟨0, 5046, 5479, 2791, 13483⟩, ⟨0, 3621, 2163, 10471, 8138⟩, ⟨0, 16242, 1519, 9171, 13729⟩]
def t3P3_mon (m : Stage2.ReducedMon 3) : Fin 4 → ModSer5 :=
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 3, 0, 0 => ![⟨8887, 3813, 15185, 11617, 9694⟩, ⟨11002, 15177, 5759, 10088, 7188⟩, ⟨3545, 2353, 1281, 6109, 363⟩, ⟨3034, 5369, 14847, 10859, 11628⟩]
  | 2, 1, 0 => ![⟨5715, 2151, 13382, 6173, 5099⟩, ⟨15450, 15774, 5707, 10142, 3344⟩, ⟨4783, 761, 4155, 12316, 4951⟩, ⟨7829, 11442, 7262, 15256, 16750⟩]
  | 2, 0, 1 => ![⟨4443, 9685, 12144, 7718, 7072⟩, ⟨13911, 6680, 1607, 3992, 15893⟩, ⟨1745, 187, 11411, 9198, 11262⟩, ⟨9958, 11525, 15347, 10537, 10776⟩]
  | 1, 2, 0 => ![⟨14274, 14912, 6055, 2047, 964⟩, ⟨13586, 567, 1788, 2228, 16338⟩, ⟨11292, 8301, 10593, 15407, 3542⟩, ⟨3573, 8826, 8773, 5622, 11854⟩]
  | 1, 1, 1 => ![⟨10781, 13078, 2933, 10822, 1437⟩, ⟨5085, 4626, 13136, 15454, 6204⟩, ⟨15812, 6611, 12586, 2056, 16498⟩, ⟨688, 12386, 5365, 5882, 7333⟩]
  | 1, 0, 2 => ![⟨9509, 15217, 13069, 14088, 8541⟩, ⟨3545, 9854, 14419, 2392, 9770⟩, ⟨12782, 14717, 4584, 10465, 6466⟩, ⟨2802, 12390, 7772, 4122, 838⟩]
  | 0, 3, 0 => ![⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩]
  | 0, 2, 1 => ![⟨2533, 1895, 10752, 14760, 15843⟩, ⟨3221, 16240, 15019, 14579, 469⟩, ⟨5516, 8506, 6214, 1400, 13265⟩, ⟨13233, 7981, 8034, 11185, 4953⟩]
  | 0, 1, 2 => ![⟨6337, 5307, 14366, 5797, 8834⟩, ⟨7995, 8588, 1635, 9371, 1055⟩, ⟨14012, 2824, 4287, 379, 12474⟩, ⟨7603, 14207, 15622, 6594, 2198⟩]
  | 0, 0, 3 => ![⟨16486, 5516, 10018, 7000, 10695⟩, ⟨3855, 2449, 13391, 4374, 16665⟩, ⟨3298, 3356, 1155, 2130, 13681⟩, ⟨9106, 6921, 16638, 12392, 3951⟩]
  | _, _, _ => 0
lemma t3P3_hmon_0 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P3_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P3_va5
    quotMul t3P3_pw5 (quotMul t3P3_pw5 (quotPow t3P3_pw5 xQ m.1.1) (quotPow t3P3_pw5 yQ m.1.2.1))
      (quotPow t3P3_pw5 t3P3_va5 m.1.2.2) 0 = t3P3_mon m 0 := by
  dsimp only; revert m; decide +kernel
lemma t3P3_hmon_1 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P3_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P3_va5
    quotMul t3P3_pw5 (quotMul t3P3_pw5 (quotPow t3P3_pw5 xQ m.1.1) (quotPow t3P3_pw5 yQ m.1.2.1))
      (quotPow t3P3_pw5 t3P3_va5 m.1.2.2) 1 = t3P3_mon m 1 := by
  dsimp only; revert m; decide +kernel
lemma t3P3_hmon_2 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P3_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P3_va5
    quotMul t3P3_pw5 (quotMul t3P3_pw5 (quotPow t3P3_pw5 xQ m.1.1) (quotPow t3P3_pw5 yQ m.1.2.1))
      (quotPow t3P3_pw5 t3P3_va5 m.1.2.2) 2 = t3P3_mon m 2 := by
  dsimp only; revert m; decide +kernel
lemma t3P3_hmon_3 (m : Stage2.ReducedMon 3) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P3_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P3_va5
    quotMul t3P3_pw5 (quotMul t3P3_pw5 (quotPow t3P3_pw5 xQ m.1.1) (quotPow t3P3_pw5 yQ m.1.2.1))
      (quotPow t3P3_pw5 t3P3_va5 m.1.2.2) 3 = t3P3_mon m 3 := by
  dsimp only; revert m; decide +kernel
lemma t3P3_hmon (m : Stage2.ReducedMon 3) (i : Fin 4) :
    let xQ : Fin 4 → ModSer5 := quotOne - quotW + ((0 - 1 : ℤ) : ModSer5) • t3P3_va5
    let yQ : Fin 4 → ModSer5 := quotW - ((0 : ℤ) : ModSer5) • t3P3_va5
    quotMul t3P3_pw5 (quotMul t3P3_pw5 (quotPow t3P3_pw5 xQ m.1.1) (quotPow t3P3_pw5 yQ m.1.2.1))
      (quotPow t3P3_pw5 t3P3_va5 m.1.2.2) i = t3P3_mon m i := by
  fin_cases i
  · exact t3P3_hmon_0 m
  · exact t3P3_hmon_1 m
  · exact t3P3_hmon_2 m
  · exact t3P3_hmon_3 m
def t3P3_gQ : Fin 15 → TruncSerQ 1 := ![⟨![1]⟩, ⟨![((647 : ℚ) / 685)]⟩, ⟨![((267 : ℚ) / 685)]⟩, ⟨![((53 : ℚ) / 685)]⟩, ⟨![((4 : ℚ) / 685)]⟩, ⟨![((1671 : ℚ) / 1370)]⟩, ⟨![((594 : ℚ) / 685)]⟩, ⟨![((63 : ℚ) / 274)]⟩, ⟨![((3 : ℚ) / 137)]⟩, ⟨![((369 : ℚ) / 685)]⟩, ⟨![((351 : ℚ) / 1370)]⟩, ⟨![((9 : ℚ) / 274)]⟩, ⟨![((69 : ℚ) / 685)]⟩, ⟨![((33 : ℚ) / 1370)]⟩, ⟨![((9 : ℚ) / 1370)]⟩]
def t3P3_pwQ : Fin 4 → TruncSerQ 1 := ![⟨![((9 : ℚ) / 1370)]⟩, ⟨![((-69 : ℚ) / 685)]⟩, ⟨![((369 : ℚ) / 685)]⟩, ⟨![((-1671 : ℚ) / 1370)]⟩]
def t3P3_qvQ : Fin 4 → TruncSerQ 1 := ![⟨![((-33 : ℚ) / 1370)]⟩, ⟨![((351 : ℚ) / 1370)]⟩, ⟨![((-594 : ℚ) / 685)]⟩, ⟨![((647 : ℚ) / 685)]⟩]
def t3P3_vaQ : Fin 4 → TruncSerQ 1 := ![⟨![((-1346 : ℚ) / 53)]⟩, ⟨![((17371 : ℚ) / 53)]⟩, ⟨![((-67079 : ℚ) / 53)]⟩, ⟨![((80830 : ℚ) / 53)]⟩]
def t3P3_fA0Q : Stage2.V 3 ℚ := mkV3 ((-90175 : ℚ) / 11374) ((-459625 : ℚ) / 11374) ((782075 : ℚ) / 11374) 25 ((366675 : ℚ) / 11374) ((-768475 : ℚ) / 5687) 0 0 ((246025 : ℚ) / 5687) ((479900 : ℚ) / 5687)
lemma t3P3_he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P3_e0) ∈
    Stage2.homSpace 3 ((([] : List (Fin 4)).map (RLineF ℚ_[7])).sum + ([(.P1, 2), (.P5, 3)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) :=
  mem_homSpace_occ [] (by decide) [(.P1, 2), (.P5, 3)] (by decide) t3P3_e0 (fun l hl => by simp at hl) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 t3P3_e0 hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P5_k3 t3P3_e0 hfQ (by decide +kernel))
lemma t3P3_hb_R (s : Fin 4) : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P3_b s)) ∈
    Stage2.homSpace 3 ((([] : List (Fin 4)).map (RLineF ℚ_[7])).sum + ([(.P1, 2), (.P5, 3)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  fin_cases s
  · exact mem_homSpace_occ [] (by decide) [(.P1, 2), (.P5, 3)] (by decide) (t3P3_b 0) (fun l hl => by simp at hl) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 (t3P3_b 0) hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P5_k3 (t3P3_b 0) hfQ (by decide +kernel))
  · exact mem_homSpace_occ [] (by decide) [(.P1, 2), (.P5, 3)] (by decide) (t3P3_b 1) (fun l hl => by simp at hl) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 (t3P3_b 1) hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P5_k3 (t3P3_b 1) hfQ (by decide +kernel))
  · exact mem_homSpace_occ [] (by decide) [(.P1, 2), (.P5, 3)] (by decide) (t3P3_b 2) (fun l hl => by simp at hl) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 (t3P3_b 2) hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P5_k3 (t3P3_b 2) hfQ (by decide +kernel))
  · exact mem_homSpace_occ [] (by decide) [(.P1, 2), (.P5, 3)] (by decide) (t3P3_b 3) (fun l hl => by simp at hl) (fun bk hbk hfQ => by rcases List.mem_cons.mp hbk with rfl | hbk; exact pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 (t3P3_b 3) hfQ (by decide +kernel); rcases List.mem_singleton.mp hbk with rfl; exact pt_le_divHom_P5_k3 (t3P3_b 3) hfQ (by decide +kernel))
lemma t3P3_disj (m : ℤ_[7]) (E : Stage2.Div ℚ_[7])
    (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2)) :
    Disjoint ((([] : List (Fin 4)).map (RLineF ℚ_[7])).sum + (([(.P1, 2), (.P5, 3)] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support ∧
    ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (t3P3_B3 j) m') ∉ E.support := by
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := t3_chow_poly_spec .P3 0 m; ⟨P, hP⟩
  constructor
  · refine disjoint_R_eff_E (([] : List (Fin 4)) : List (Fin 4)) ([(.P1, 2), (.P5, 3)] : List (Disk11 × ℤ)) E ?_ ?_
    · intro l hl; simp at hl
    · intro bk hbk; rcases List.mem_cons.mp hbk with rfl | hbk
      · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (1 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P3 .P1 m 0 1 (by decide +kernel))
      · rcases List.mem_singleton.mp hbk with rfl
        exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P3 .P5 m 0 0 (by decide +kernel))
  · intro j m'; fin_cases j
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V0 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P3 .V0 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V1 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P3 .V1 m m' 0 (by decide +kernel))
    · exact hE.notMem_support_ptPlace_of_chowW_ne_zero hpoly .V3 m' (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P3 .V3 m m' 0 (by decide +kernel))
theorem t3P3_cert :
    ∃ (vA : Fin 4 → PowerSeries ℤ_[7])
      (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat 0 (t3PwPS .P3 0) vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P3_b s))).det) ≠ 0)
      (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P3 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P3_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P3_b s)) hM_det)) (t3P3_B3 j)) = 0)
      (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF 0 (t3PwPS .P3 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P3_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P3_b s)) hM_det)) (t3P3_B3 j)))) ≠ 0),
      let fA := chowMovingF 0 (t3PwPS .P3 0) vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P3_e0) (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P3_b s)) hM_det
      (∀ e, toModSer5 (fA e) = t3P3_fA5 e) ∧
      (∀ j, PadicInt.toZModPow 4 (m0 j) = (t3P3_m4 j : ZMod (7 ^ 4))) ∧
      (∀ j, toModSer5 (henselRootPSFrom 3 fA (t3P3_B3 j) (m0 j) (h0 j) (h1 j)) = t3P3_s5 j) ∧
      (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P3_fA0Q) ∧
      (∀ (E0 : Stage2.Div ℚ_[7]), IsChowWDiv 4 E0 (qcT3DenW (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2) (fun a b c => qcT3ChowW a b c (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2) → let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA); ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q = (([] : List (Fin 4)).map (RLineF ℚ_[7])).sum + ([(.P1, (2 : ℤ)), (.P5, (3 : ℤ))].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum + E0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t3P3_B3 j) (m0 j))) 1) ∧
      (∀ (m : ℤ_[7]), m ≠ 0 → ∀ (E : Stage2.Div ℚ_[7]) (hE : IsChowWDiv 4 E (qcT3DenW (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2) (fun a b c => qcT3ChowW a b c (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2)), (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) : ℚ_[7]) ≠ 0 → (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7]) ≠ 0 → let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA (t3P3_B3 j) (m0 j) (h0 j) (h1 j)); (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3P3_m4 j) (t3P3_s5 j) (PadicInt.toZModPow 5 m))) ∧ Disjoint (ptDiv0Q7 .P3 m).1.support (subD0Q7 4 E hE.deg).1.support ∧ h7LocQ7 (ptDiv0Q7 .P3 m) (subD0Q7 4 E hE.deg) = log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) : ℚ_[7]) / (((diskParam .P3 m).1 : ℚ_[7]) + (diskParam .P3 m).2.1 + (diskParam .P3 m).2.2) ^ 3) / (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA 1 0 0) : ℚ_[7])) + ((([] : List (Fin 4)).length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P3 m) baseOffsetQ7 + (([] : List (Fin 4)).map (fun l => h7LocQ7 (ptDiv0Q7 .P3 m) (rlineWDiv l))).sum - ([(.P1, (2 : ℤ)), (.P5, (3 : ℤ))].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 bk.1))).sum - ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 (t3P3_B3 j)) + h7LocQ7 (ptDiv0Q7 .P3 m) ⟨tinyDiv [(t3P3_B3 j, mB j, 0)], degDiv_tinyDiv _⟩)) := by
  rcases toModSer5_t3PwQv .P3 0 t3P3_g5 t3P3_invD5 (by decide +kernel) (by intro k; fin_cases k <;> decide +kernel) t3P3_pw5 t3P3_qv5 (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hPw5, hQv5⟩
  rcases certify_chowVA0 (t3PwPS .P3 0) (t3QvPS .P3 0) t3P3_pw5 t3P3_qv5 t3P3_invDisc5 t3P3_va5 hPw5 hQv5 (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) with ⟨hD_u, hVA5, hVA_all⟩
  let vA := chowVA 0 (t3PwPS .P3 0) (t3QvPS .P3 0) (fun _ h => by omega) hD_u (fun _ _ h => by omega)
  rcases moving_chow_cubic_cert_occ (by omega) (by omega) .P3 0 (t3PwPS .P3 0) vA t3P3_pw5 t3P3_va5 hPw5 hVA5
    (fun m _ => ⟨(hVA_all m).1, fun _ _ => trivial⟩) (t3QvPS .P3 0) (fun m _ => (hVA_all m).2) ([] : List (Fin 4)) [(.P1, 2), (.P5, 3)] t3P3_B3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t3P3_e0 t3P3_b t3P3_he0_R t3P3_hb_R t3P3_M5 t3P3_rhs5 t3P3_beta5 t3P3_fA5
    (by dsimp only; intro i j; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P3_mon t3P3_hmon]; fin_cases i <;> fin_cases j <;> decide +kernel) (by dsimp only; intro i; rw [evalV3_quot_eq_of_mon _ _ _ _ _ t3P3_mon t3P3_hmon]; fin_cases i <;> decide +kernel)
    (mod5To7_det_ne_zero_of_inv t3P3_M5 t3P3_invM7 (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
    ⟨⟨(3, 0, 0), by decide⟩, by decide⟩
    t3P3_m4 t3P3_s5 (by decide) (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (by intro j; fin_cases j <;> decide +kernel) (by intro j; fin_cases j <;> decide +kernel)
    (fun j m' => notMem_R_eff_pt ([] : List (Fin 4)) [(.P1, 2), (.P5, 3)] (t3P3_B3 j) m' (by fin_cases j <;> decide)) with
    ⟨hM_det, m0, h0, h1, hfA5, hm4, hs5, hall⟩
  rcases toTruncSerQ7_t3PwQv_mul .P3 0 (TruncSerQ.trunc (by decide : 1 ≤ 3) 1) (TruncSerQ.trunc (by decide : 1 ≤ 3) (TruncSerQ.lin 3 0)) (TruncSerQ.trunc (by decide : 1 ≤ 3) wQ3_P3) t3P3_gQ ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.2.2⟩ (by intro k; fin_cases k <;> (dsimp only [qcEvalDeg5]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) t3P3_pwQ t3P3_qvQ (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; apply truncSerQ_eq_of_coeff; decide +kernel) with ⟨hPwQ_full, hQvQ_full⟩
  have hVAQ : ∀ i, toTruncSerQ7Hom 1 (vA i) = truncSerQToQ7 1 (t3P3_vaQ i) :=
    toTruncSerQ7_chowVA (t3PwPS .P3 0) (t3QvPS .P3 0) _ hD_u _ t3P3_pwQ t3P3_qvQ hPwQ_full hQvQ_full t3P3_vaQ (by intro i; fin_cases i <;> (apply truncSerQ_eq_of_coeff; decide +kernel))
  have hfA0_rat := chowMovingF_const_eq_rat 0 (t3PwPS .P3 0) vA t3P3_e0 t3P3_b hM_det (fun i => (t3P3_pwQ i).coeff ⟨0, by omega⟩) (fun i => (t3P3_vaQ i).coeff ⟨0, by omega⟩) (![((14667 : ℚ) / 11374), ((-30739 : ℚ) / 5687), ((49205 : ℚ) / 5687), ((19196 : ℚ) / 5687)]) t3P3_fA0Q
    (fun i => by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hPwQ_full i))
    (fun i => by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hVAQ i))
    (by dsimp only; funext i; fin_cases i <;> decide +kernel) (by intro e; revert e; decide +kernel)
  exact ⟨vA, hM_det, m0, h0, h1, hfA5, hm4, hs5, hfA0_rat, (fun E0 hE0 => divHom_chowMovingF_at_zero (by omega) (by omega) 0 (t3PwPS .P3 0) (t3QvPS .P3 0) vA (hVA_all 0) ([] : List (Fin 4)) [(.P1, 2), (.P5, 3)] t3P3_B3 (by decide) (by decide) t3P3_e0 t3P3_b t3P3_he0_R t3P3_hb_R hM_det m0 t3P3_fA5 hfA5 ⟨⟨(3, 0, 0), by decide⟩, by decide⟩ h0 h1 (fun j m' => notMem_R_eff_pt ([] : List (Fin 4)) [(.P1, 2), (.P5, 3)] (t3P3_B3 j) m' (by fin_cases j <;> decide)) E0 _ _ hE0 (t3_chow_poly_spec .P3 0 0) (t3P3_disj 0 E0 hE0).1 (t3P3_disj 0 E0 hE0).2), (fun m hm E hE hfQ hfP0 => let h := hall m hm E _ _ hE (t3_chow_poly_spec .P3 0 m) (t3P3_disj m E hE).1 (t3P3_disj m E hE).2 hfQ hfP0; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)⟩

end BdmtvSplitCartan13.Stage4

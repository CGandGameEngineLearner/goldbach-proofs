import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP23Mov

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied Residue Disk `P2`
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ### Direct Tangent-Residual `tanRes` `tanP2` (`P2`, `S1=P3`, `S2=P6`) -/
private def tanP2_Ltan5 : Stage2.V 1 ModSer5 := Stage2.linFormV1 ⟨16806, 16803, 16798, 16772, 16638⟩ ⟨1, 4, 7, 21, 98⟩ ⟨1, 0, 16793, 16752, 16579⟩
private def tanP2_s5_1 : ModSer5 := ⟨0, 5605, 11833, 596, 9013⟩
private def tanP2_s5_2 : ModSer5 := ⟨0, 5603, 14745, 13597, 5974⟩
private lemma tanP2_hLtan5 (e : Stage2.ReducedMon 1) :
    toModSer5 (tanLineCoordsV1 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS e) = tanP2_Ltan5 e := by
  rcases toModSer5_coords .P2 with ⟨hx, hy, hz⟩
  unfold tanLineCoordsV1 tanP2_Ltan5
  rw [show toModSer5 (Stage2.linFormV1 _ _ _ e) = Stage2.linFormV1 (toModSer5 _) (toModSer5 _) (toModSer5 _) e from congrFun (mapV_linFormV1 toModSer5 _ _ _) e]
  simp only [qfDx, qfDy, qfDz, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hx, hy, hz]
  revert e; decide +kernel
private theorem tanP2_cert (m : ℤ_[7]) :
    ∃ m1 m2 : ℤ_[7],
      Disjoint (ptDiv0Q7 .P2 m).1.support (subD0Q7 2 (tanResDivQ7 .P2 m) (degDiv_tanResDivQ7 .P2 m)).1.support ∧
      h7LocQ7 (ptDiv0Q7 .P2 m) (subD0Q7 2 (tanResDivQ7 .P2 m) (degDiv_tanResDivQ7 .P2 m)) =
        h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P3) + h7LocQ7 (ptDiv0Q7 .P2 m) ⟨tinyDiv [(.P3, m1, 0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P6) + h7LocQ7 (ptDiv0Q7 .P2 m) ⟨tinyDiv [(.P6, m2, 0)], degDiv_tinyDiv _⟩ ∧
      mod5To4 (PadicInt.toZModPow 5 m1) = mod5To4 (henselM5 0 tanP2_s5_1 (PadicInt.toZModPow 5 m)) ∧
      mod5To4 (PadicInt.toZModPow 5 m2) = mod5To4 (henselM5 0 tanP2_s5_2 (PadicInt.toZModPow 5 m)) :=
  direct_tanRes_hensel .P2 .P3 .P6 (by decide) (by decide) (by decide) (by decide) (by decide)
    tanP2_Ltan5 tanP2_hLtan5 0 0 tanP2_s5_1 tanP2_s5_2 rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) m
private def zrB_P2_F : Stage2.V 3 ℤ := mkV3 0 1 (-2) (-1) 1 4 0 0 (-4) 1
private def zrB_P2_pw0 : Fin 3 → ℚ := ![((-3 : ℚ) / 520), ((7 : ℚ) / 52), ((-89 : ℚ) / 130)]
private def zrB_P2_qv0 : Fin 3 → ℚ := ![((1 : ℚ) / 26), ((-2 : ℚ) / 5), ((58 : ℚ) / 65)]
private def zrB_P2_vA0 : Fin 3 → ℚ := ![((7 : ℚ) / 8), (-12 : ℚ), ((65 : ℚ) / 2)]
private lemma zrB_P2_divHom (E0 : Stage2.Div ℚ_[7])
    (hE0 : IsChowWDiv 3 E0 (t2DenW (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2))
    (hFQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrB_P2_F) ≠ 0) :
    Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrB_P2_F)) hFQ =
      E0 + ([(.P0, 1), (.P1, 2), (.P2, 4), (.P4, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum := by
  rcases toTruncSerQ7_t2PwQv_mul .P2 0 (TruncSerQ.trunc (by decide : 1 ≤ 6) 1) (TruncSerQ.trunc (by decide : 1 ≤ 6) (TruncSerQ.lin 6 1)) (TruncSerQ.trunc (by decide : 1 ≤ 6) wQ6_P2) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P2_6.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2⟩ (![⟨![((-3 : ℚ) / 520)]⟩, ⟨![((7 : ℚ) / 52)]⟩, ⟨![((-89 : ℚ) / 130)]⟩]) (![⟨![((1 : ℚ) / 26)]⟩, ⟨![((-2 : ℚ) / 5)]⟩, ⟨![((58 : ℚ) / 65)]⟩]) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel) with ⟨hPw1, hQv1⟩
  have hspec := t2_chow_poly_spec .P2 0 0
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT2ChowW (-t) 1 c (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := hspec; ⟨P, hP⟩
  have hcp :
      ∃ chowP : Polynomial (Polynomial ℚ_[7]),
        (∀ t c : ℚ_[7], qcT2ChowW (-t) 1 c (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2 = (chowP.eval (Polynomial.C c)).eval t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ 3) * (qcT2ChowW (-t) 1 (0 : ℚ_[7]) (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2 / t2DenW (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2) = evalMonic (fun i => (zrB_P2_pw0 i : ℚ_[7])) t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (3 - 1)) * ((Polynomial.derivative chowP).eval (Polynomial.C (0 : ℚ_[7]))).eval t / t2DenW (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2 = evalQuot (fun i => (zrB_P2_qv0 i : ℚ_[7])) t) := by
    rcases hspec with ⟨P, h1, h2, h3⟩
    have hevP : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t2PwPS .P2 0 i) : ℚ_[7]) = (zrB_P2_pw0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by decide⟩) (hPw1 i)).trans (by change ((((![⟨![((-3 : ℚ) / 520)]⟩, ⟨![((7 : ℚ) / 52)]⟩, ⟨![((-89 : ℚ) / 130)]⟩] : Fin 3 → TruncSerQ 1) i).coeff ⟨0, by decide⟩ : ℚ) : ℚ_[7]) = _; congr 1; clear * - i; revert i; decide +kernel)
    have hevQ : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t2QvPS .P2 0 i) : ℚ_[7]) = (zrB_P2_qv0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by decide⟩) (hQv1 i)).trans (by change ((((![⟨![((1 : ℚ) / 26)]⟩, ⟨![((-2 : ℚ) / 5)]⟩, ⟨![((58 : ℚ) / 65)]⟩] : Fin 3 → TruncSerQ 1) i).coeff ⟨0, by decide⟩ : ℚ) : ℚ_[7]) = _; congr 1; clear * - i; revert i; decide +kernel)
    exact ⟨P, h1, fun t => (h2 t).trans (by congr 1; funext i; exact hevP i), fun t => (h3 t).trans (by congr 1; funext i; exact hevQ i)⟩
  refine divHom_zeroRes_v3_eq (by omega) 0 E0 _ _ hE0 zrB_P2_pw0 zrB_P2_qv0 zrB_P2_vA0 hcp
    (by decide +kernel) (by funext i; fin_cases i <;> decide +kernel) zrB_P2_F hFQ
    (by dsimp only; funext i; fin_cases i <;> decide +kernel) [(.P0, 1), (.P1, 2), (.P2, 4), (.P4, 2)] (by decide) (by decide) (by decide) ?_
  intro bk hbk
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P0 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P0 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P2 .P0 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P0 1 (by omega) (TruncSerQ.trunc (by decide : 1 ≤ 9) 1) (TruncSerQ.trunc (by decide : 1 ≤ 9) (TruncSerQ.lin 9 0)) (TruncSerQ.trunc (by decide : 1 ≤ 9) wQ9_P0) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 9) _ _ toTruncSerQ7_P0_9.1, toTruncSerQ7_trunc (by decide : 1 ≤ 9) _ _ toTruncSerQ7_P0_9.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 9) _ _ toTruncSerQ7_P0_9.2.2⟩ zrB_P2_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P0 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P1 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (1 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P2 .P1 0 0 1 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P1 2 (by omega) (TruncSerQ.trunc (by decide : 2 ≤ 6) wQ6_P1) (TruncSerQ.trunc (by decide : 2 ≤ 6) 1) (TruncSerQ.trunc (by decide : 2 ≤ 6) (TruncSerQ.lin 6 0)) ⟨toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P1_6.1, toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P1_6.2.1, toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P1_6.2.2⟩ zrB_P2_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P1 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P2 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P2 .P2 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P2 4 (by omega) (TruncSerQ.trunc (by decide : 4 ≤ 6) 1) (TruncSerQ.trunc (by decide : 4 ≤ 6) (TruncSerQ.lin 6 1)) (TruncSerQ.trunc (by decide : 4 ≤ 6) wQ6_P2) ⟨toTruncSerQ7_trunc (by decide : 4 ≤ 6) _ _ toTruncSerQ7_P2_6.1, toTruncSerQ7_trunc (by decide : 4 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1, toTruncSerQ7_trunc (by decide : 4 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2⟩ zrB_P2_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P2 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_singleton.mp hbk with rfl
  have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P4 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P2 .P4 0 0 0 (by decide +kernel)))
  have hord := pt_le_divHom_truncN_d .P4 2 (by omega) 1 (TruncSerQ.lin 2 1) wQ2_P4 toTruncSerQ7_P4_2 zrB_P2_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P4 0))
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
  dsimp only; rw [hE0_0, zero_add]; exact hord
private def zrA_P2_F : Stage2.V 3 ℤ := mkV3 (-1) 3 (-1) (-2) 0 3 0 0 (-3) 1
private def zrA_P2_pw0 : Fin 4 → ℚ := ![((2 : ℚ) / 17), ((-16 : ℚ) / 17), ((45 : ℚ) / 17), ((-101 : ℚ) / 34)]
private def zrA_P2_qv0 : Fin 4 → ℚ := ![((-3 : ℚ) / 17), ((15 : ℚ) / 17), ((-39 : ℚ) / 34), ((3 : ℚ) / 17)]
private def zrA_P2_vA0 : Fin 4 → ℚ := ![18, ((-181 : ℚ) / 2), ((269 : ℚ) / 2), (-51 : ℚ)]
private lemma zrA_P2_divHom (E0 : Stage2.Div ℚ_[7])
    (hE0 : IsChowWDiv 4 E0 (qcT3DenW (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2))
    (hE0_P2 : E0 (Stage2.ptPlace (diskParamPt .P2 0)) ≤ 1)
    (hFQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P2_F) ≠ 0) :
    Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P2_F)) hFQ =
      E0 + ([(.P1, 2), (.P2, 2), (.P4, 3), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum := by
  rcases toTruncSerQ7_t3PwQv_mul .P2 0 (TruncSerQ.trunc (by decide : 1 ≤ 6) 1) (TruncSerQ.trunc (by decide : 1 ≤ 6) (TruncSerQ.lin 6 1)) (TruncSerQ.trunc (by decide : 1 ≤ 6) wQ6_P2) (![⟨![1]⟩, ⟨![((3 : ℚ) / 17)]⟩, ⟨![((-3 : ℚ) / 17)]⟩, ⟨![((-3 : ℚ) / 34)]⟩, ⟨![0]⟩, ⟨![((101 : ℚ) / 34)]⟩, ⟨![((39 : ℚ) / 34)]⟩, ⟨![((3 : ℚ) / 34)]⟩, ⟨![((-3 : ℚ) / 68)]⟩, ⟨![((45 : ℚ) / 17)]⟩, ⟨![((15 : ℚ) / 17)]⟩, ⟨![((3 : ℚ) / 34)]⟩, ⟨![((16 : ℚ) / 17)]⟩, ⟨![((3 : ℚ) / 17)]⟩, ⟨![((2 : ℚ) / 17)]⟩]) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P2_6.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2⟩ (by intro k; fin_cases k <;> (dsimp only [qcEvalDeg5]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (![⟨![((2 : ℚ) / 17)]⟩, ⟨![((-16 : ℚ) / 17)]⟩, ⟨![((45 : ℚ) / 17)]⟩, ⟨![((-101 : ℚ) / 34)]⟩]) (![⟨![((-3 : ℚ) / 17)]⟩, ⟨![((15 : ℚ) / 17)]⟩, ⟨![((-39 : ℚ) / 34)]⟩, ⟨![((3 : ℚ) / 17)]⟩]) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; apply truncSerQ_eq_of_coeff; decide +kernel) with ⟨hPw1, hQv1⟩
  have hspec := t3_chow_poly_spec .P2 0 0
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := hspec; ⟨P, hP⟩
  have hcp :
      ∃ chowP : Polynomial (Polynomial ℚ_[7]),
        (∀ t c : ℚ_[7], qcT3ChowW (-t) 1 c (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2 = (chowP.eval (Polynomial.C c)).eval t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ 4) * (qcT3ChowW (-t) 1 (0 : ℚ_[7]) (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2 / qcT3DenW (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2) = evalMonic (fun i => (zrA_P2_pw0 i : ℚ_[7])) t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (4 - 1)) * ((Polynomial.derivative chowP).eval (Polynomial.C (0 : ℚ_[7]))).eval t / qcT3DenW (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2 = evalQuot (fun i => (zrA_P2_qv0 i : ℚ_[7])) t) := by
    rcases hspec with ⟨P, h1, h2, h3⟩
    have hevP : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t3PwPS .P2 0 i) : ℚ_[7]) = (zrA_P2_pw0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by decide⟩) (hPw1 i)).trans (by change ((((![⟨![((2 : ℚ) / 17)]⟩, ⟨![((-16 : ℚ) / 17)]⟩, ⟨![((45 : ℚ) / 17)]⟩, ⟨![((-101 : ℚ) / 34)]⟩] : Fin 4 → TruncSerQ 1) i).coeff ⟨0, by decide⟩ : ℚ) : ℚ_[7]) = _; congr 1; clear * - i; revert i; decide +kernel)
    have hevQ : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t3QvPS .P2 0 i) : ℚ_[7]) = (zrA_P2_qv0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by decide⟩) (hQv1 i)).trans (by change ((((![⟨![((-3 : ℚ) / 17)]⟩, ⟨![((15 : ℚ) / 17)]⟩, ⟨![((-39 : ℚ) / 34)]⟩, ⟨![((3 : ℚ) / 17)]⟩] : Fin 4 → TruncSerQ 1) i).coeff ⟨0, by decide⟩ : ℚ) : ℚ_[7]) = _; congr 1; clear * - i; revert i; decide +kernel)
    exact ⟨P, h1, fun t => (h2 t).trans (by congr 1; funext i; exact hevP i), fun t => (h3 t).trans (by congr 1; funext i; exact hevQ i)⟩
  refine divHom_zeroRes_v3_eq (by omega) 0 E0 _ _ hE0 zrA_P2_pw0 zrA_P2_qv0 zrA_P2_vA0 hcp
    (by decide +kernel) (by funext i; fin_cases i <;> decide +kernel) zrA_P2_F hFQ
    (by dsimp only; funext i; fin_cases i <;> decide +kernel) [(.P1, 2), (.P2, 2), (.P4, 3), (.P5, 1)] (by decide) (by decide) (by decide) ?_
  intro bk hbk
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P1 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P2 .P1 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P1 2 (by omega) (TruncSerQ.trunc (by decide : 2 ≤ 6) wQ6_P1) (TruncSerQ.trunc (by decide : 2 ≤ 6) 1) (TruncSerQ.trunc (by decide : 2 ≤ 6) (TruncSerQ.lin 6 0)) ⟨toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P1_6.1, toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P1_6.2.1, toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P1_6.2.2⟩ zrA_P2_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P1 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hord := pt_le_divHom_truncN_d .P2 3 (by omega) (TruncSerQ.trunc (by decide : 3 ≤ 6) 1) (TruncSerQ.trunc (by decide : 3 ≤ 6) (TruncSerQ.lin 6 1)) (TruncSerQ.trunc (by decide : 3 ≤ 6) wQ6_P2) ⟨toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.1, toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1, toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2⟩ zrA_P2_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P2 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; omega
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P4 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P2 .P4 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P4 3 (by omega) (TruncSerQ.trunc (by decide : 3 ≤ 5) 1) (TruncSerQ.trunc (by decide : 3 ≤ 5) (TruncSerQ.lin 5 1)) (TruncSerQ.trunc (by decide : 3 ≤ 5) wQ5_P4) ⟨toTruncSerQ7_trunc (by decide : 3 ≤ 5) _ _ toTruncSerQ7_P4_5.1, toTruncSerQ7_trunc (by decide : 3 ≤ 5) _ _ toTruncSerQ7_P4_5.2.1, toTruncSerQ7_trunc (by decide : 3 ≤ 5) _ _ toTruncSerQ7_P4_5.2.2⟩ zrA_P2_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P4 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_singleton.mp hbk with rfl
  have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P5 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P2 .P5 0 0 0 (by decide +kernel)))
  have hord := pt_le_divHom_truncN_d .P5 1 (by omega) (TruncSerQ.trunc (by decide : 1 ≤ 3) 1) (TruncSerQ.trunc (by decide : 1 ≤ 3) (TruncSerQ.lin 3 (-1))) (TruncSerQ.trunc (by decide : 1 ≤ 3) wQ3_P5) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P5_3.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P5_3.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P5_3.2.2⟩ zrA_P2_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P5 0))
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
  dsimp only; rw [hE0_0, zero_add]; exact hord

private lemma p2_uConst_lead
    (h30 : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P2_fA0Q ≠ 0)
    (h20 : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P2_fA0Q ≠ 0)
    (hA : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P2_F) ≠ 0)
    (hB : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P2_F) ≠ 0)
    (hL1 : Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (1 : ℚ) 1 1) ≠ 0)
    (hZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 ≠ 0)
    (hY2 : Stage2.mapV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 ≠ 0)
    (hXmZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0)
    (hXmYmZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 ≠ 0) :
    let u :=
      (Stage2.toFuncFieldUnit 3 _ h30) ^ (3 : ℤ) *
      (Stage2.toFuncFieldUnit 3 _ hA) ^ (-3 : ℤ) *
      (Stage2.toFuncFieldUnit 3 _ hB) ^ (3 : ℤ) *
      (Stage2.toFuncFieldUnit 3 _ h20) ^ (-3 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hL1) ^ (-3 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hZ) ^ (-12 : ℤ) *
      (Stage2.toFuncFieldUnit 2 _ hY2) ^ (7 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hXmZ) ^ (-2 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hXmYmZ) ^ (3 : ℤ)
    HasLeadAt .P2 (Stage2.toFuncFieldUnit 3 _ h30) (-2) (-3 : ℚ_[7]) ∧
    Disjoint (Stage2.divFuncRaw u).support (baseDiv0Q7 .P2).1.support ∧
    h7LocQ7 (baseDiv0Q7 .P2) (Stage2.divFunc u) = log7 (-125 : ℚ_[7]) := by
  intro u
  have hzP2 : ∀ j : Fin 5, j.1 < 1 → wQ5_P2.coeff j = 0 := by decide
  have hzP2r : wQ5_P2.coeff ⟨1, by decide⟩ = (-1 : ℚ) := by decide
  have h30_P2 := hasLeadAt_of_truncQ .P2 1 (TruncSerQ.lin 5 1) wQ5_P2 toTruncSerQ7_P2_5 1 (by decide) (-1) (by norm_num) hzP2 hzP2r t3P2_fA0Q h30 1 (by decide) 3 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hA_P2 := hasLeadAt_of_truncQ .P2 1 (TruncSerQ.lin 5 1) wQ5_P2 toTruncSerQ7_P2_5 1 (by decide) (-1) (by norm_num) hzP2 hzP2r _ hA 3 (by decide) 3 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hB_P2 := hasLeadAt_of_truncQ .P2 1 (TruncSerQ.lin 5 1) wQ5_P2 toTruncSerQ7_P2_5 1 (by decide) (-1) (by norm_num) hzP2 hzP2r _ hB 4 (by decide) 4 (by norm_num) (by decide +kernel) (by decide +kernel)
  have h20_P2 := hasLeadAt_of_truncQ .P2 1 (TruncSerQ.lin 5 1) wQ5_P2 toTruncSerQ7_P2_5 1 (by decide) (-1) (by norm_num) hzP2 hzP2r t2P2_fA0Q h20 0 (by decide) (-4) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hL1_P2 := hasLeadAt_of_truncQ .P2 1 (TruncSerQ.lin 5 1) wQ5_P2 toTruncSerQ7_P2_5 1 (by decide) (-1) (by norm_num) hzP2 hzP2r _ hL1 0 (by decide) 2 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hZ_P2 := hasLeadAt_of_truncQ .P2 1 (TruncSerQ.lin 5 1) wQ5_P2 toTruncSerQ7_P2_5 1 (by decide) (-1) (by norm_num) hzP2 hzP2r certLineZ_V1 hZ 1 (by decide) (-1) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hY2_P2 := hasLeadAt_of_truncQ .P2 1 (TruncSerQ.lin 5 1) wQ5_P2 toTruncSerQ7_P2_5 1 (by decide) (-1) (by norm_num) hzP2 hzP2r certConicY2mXZ_V2 hY2 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmZ_P2 := hasLeadAt_of_truncQ .P2 1 (TruncSerQ.lin 5 1) wQ5_P2 toTruncSerQ7_P2_5 1 (by decide) (-1) (by norm_num) hzP2 hzP2r certLineXmZ_V1 hXmZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmYmZ_P2 := hasLeadAt_of_truncQ .P2 1 (TruncSerQ.lin 5 1) wQ5_P2 toTruncSerQ7_P2_5 1 (by decide) (-1) (by norm_num) hzP2 hzP2r certLineXmYmZ_V1 hXmYmZ 2 (by decide) 2 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hzP0 : ∀ j : Fin 4, j.1 < 2 → wQ4_P0.coeff j = 0 := by decide
  have hzP0r : wQ4_P0.coeff ⟨2, by decide⟩ = (1 : ℚ) := by decide
  have h30_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r t3P2_fA0Q h30 0 (by decide) (-1) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hA_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r _ hA 0 (by decide) (-1) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hB_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r _ hB 1 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have h20_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r t2P2_fA0Q h20 0 (by decide) 5 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hL1_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r _ hL1 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineZ_V1 hZ 2 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hY2_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certConicY2mXZ_V2 hY2 3 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineXmZ_V1 hXmZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmYmZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineXmYmZ_V1 hXmYmZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have huP2 : HasLeadAt .P2 u 0 (-1 : ℚ_[7]) := by
    convert ((((((((h30_P2.zpow 3).mul (hA_P2.zpow (-3))).mul (hB_P2.zpow 3)).mul (h20_P2.zpow (-3))).mul (hL1_P2.zpow (-3))).mul (hZ_P2.zpow (-12))).mul (hY2_P2.zpow 7)).mul (hXmZ_P2.zpow (-2))).mul (hXmYmZ_P2.zpow 3) using 1 <;> norm_num
  have huP0 : HasLeadAt .P0 u 0 ((1 : ℚ_[7]) / 125) := by
    convert ((((((((h30_P0.zpow 3).mul (hA_P0.zpow (-3))).mul (hB_P0.zpow 3)).mul (h20_P0.zpow (-3))).mul (hL1_P0.zpow (-3))).mul (hZ_P0.zpow (-12))).mul (hY2_P0.zpow 7)).mul (hXmZ_P0.zpow (-2))).mul (hXmYmZ_P0.zpow 3) using 1 <;> norm_num
  have h30_P2' : HasLeadAt .P2 (Stage2.toFuncFieldUnit 3 _ h30) (-2) (-3 : ℚ_[7]) := by
    convert h30_P2 using 1 <;> norm_num
  rcases h7LocQ7_baseDiv0_divFunc_of_hasLeadAt .P2 u (-1 : ℚ_[7]) ((1 : ℚ_[7]) / 125) huP2 huP0 with ⟨hd, hl⟩
  refine ⟨h30_P2', hd, ?_⟩
  rw [hl]; congr 1; norm_num

private def p2_g5_Q6 : TruncSerQ 6 := ⟨![0, 0, 0, 0, 0, (-3 : ℚ)]⟩
private def p2_g5_M7 : ModSerN 7 := ⟨![0, 0, 0, 0, 0, 16804, 16788]⟩
private def p2_f4_Q4 : TruncSerQ 4 := ⟨![0, 0, 0, 4]⟩
private def p2_f4_M5 : ModSerN 5 := ⟨![0, 0, 0, 4, 32]⟩
private def p2_z_Q2 : TruncSerQ 2 := ⟨![0, (-1 : ℚ)]⟩
private def p2_z_M5 : ModSerN 5 := ⟨![0, 16806, 16805, 16800, 16774]⟩
private def p2_xmyz_Q3 : TruncSerQ 3 := ⟨![0, 0, 2]⟩
private def p2_xmyz_M5 : ModSerN 5 := ⟨![0, 0, 2, 7, 33]⟩
private def p2_f3Q_Q2 : TruncSerQ 2 := ⟨![0, 6]⟩
private def p2_f3Q_M5 : ModSerN 5 := ⟨![0, 6, 16782, 96, 16379]⟩
private def p2_f2Q_5 : ModSer5 := ⟨16803, 5649, 3067, 13773, 9358⟩
private def p2_f2P0_5 : ModSer5 := ⟨5, 16704, 7100, 10435, 15967⟩
private def p2_f3P0_5 : ModSer5 := ⟨16806, 3, 16791, 52, 16534⟩
private def p2_hess_5 : ModSer5 := ⟨16805, 16786, 16693, 16339, 14875⟩
private def p2_dx_5 : ModSer5 := ⟨16806, 16803, 16798, 16772, 16638⟩
private def p2_xmz_5 : ModSer5 := ⟨1, 1, 2, 7, 33⟩
private def p2_l1_5 : ModSer5 := ⟨2, 0, 16805, 16800, 16774⟩
private def p2_l0_5 : ModSer5 := ⟨1, 16805, 16801, 16786, 16708⟩
private def p2_pU1_2 : ModSerN 2 := ⟨![8807, 7804]⟩
private def p2_qU1_2 : ModSerN 2 := ⟨![14759, 13312]⟩
private def p2_pU2_2 : ModSerN 2 := ⟨![24, 16607]⟩
private def p2_qU2_2 : ModSerN 2 := ⟨![16687, 1652]⟩

private lemma p2_g5_Q6_eq : toTruncSerQ7Hom 6 (qcG5Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = truncSerQToQ7 6 p2_g5_Q6 := by
  have hQ := toTruncSerQ7_P2_6
  have h : toTruncSerQ7Hom 6 (qcG5Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) =
      truncSerQToQ7 6 (qcG5Prim 1 (TruncSerQ.lin 6 1) wQ6_P2) := by
    simp only [qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hQ.1, hQ.2.1, hQ.2.2]
  rw [h]; congr 1; dsimp only [qcG5Prim]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p2_g5_M7_eq : toModSerN 7 (qcG5Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = p2_g5_M7 := by
  have hM := toModSerN7_coords_P2
  have h : toModSerN 7 (qcG5Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) =
      qcG5Prim (1 : ModSerN 7) (ModSerN.lin 7 1) w7_P2_occ := by
    simp only [qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hM.1, hM.2.1, hM.2.2]
  rw [h]; dsimp only [qcG5Prim]; simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel

private lemma p2_f4_Q4_eq : toTruncSerQ7Hom 4 (qcF4Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = truncSerQToQ7 4 p2_f4_Q4 := by
  have hx := toTruncSerQ7_trunc (by decide : 4 ≤ 6) _ _ toTruncSerQ7_P2_6.1
  have hy := toTruncSerQ7_trunc (by decide : 4 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1
  have hz := toTruncSerQ7_trunc (by decide : 4 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2
  have h : toTruncSerQ7Hom 4 (qcF4Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) =
      truncSerQToQ7 4 (qcF4Prim (TruncSerQ.trunc (by decide : 4 ≤ 6) 1) (TruncSerQ.trunc (by decide : 4 ≤ 6) (TruncSerQ.lin 6 1)) (TruncSerQ.trunc (by decide : 4 ≤ 6) wQ6_P2)) := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  rw [h]; congr 1; dsimp only [qcF4Prim]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p2_f4_M5_eq : toModSerN 5 (qcF4Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = p2_f4_M5 := by
  rcases toModSer5_coords .P2 with ⟨hx, hy, hz⟩
  have h5 : toModSer5 (qcF4Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = qcF4Prim (diskX5 .P2) (diskY5 .P2) (diskZ5 .P2) := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  rw [toModSerN5_of_toModSer5 h5]; apply modSerN_eq_of_coeff; decide +kernel

private lemma p2_z_Q2_eq : toTruncSerQ7Hom 2 (diskSpec .P2).zPS = truncSerQToQ7 2 p2_z_Q2 := by
  rw [toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p2_z_M5_eq : toModSerN 5 (diskSpec .P2).zPS = p2_z_M5 := by
  rw [toModSerN5_of_toModSer5 (toModSer5_coords .P2).2.2]; apply modSerN_eq_of_coeff; decide +kernel

private lemma p2_xmyz_Q3_eq : toTruncSerQ7Hom 3 ((diskSpec .P2).xPS - (diskSpec .P2).yPS - (diskSpec .P2).zPS) = truncSerQToQ7 3 p2_xmyz_Q3 := by
  have hx := toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.1
  have hy := toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1
  have hz := toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2
  rw [map_sub, map_sub, hx, hy, hz, ← map_sub, ← map_sub]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p2_xmyz_M5_eq : toModSerN 5 ((diskSpec .P2).xPS - (diskSpec .P2).yPS - (diskSpec .P2).zPS) = p2_xmyz_M5 := by
  rcases toModSer5_coords .P2 with ⟨hx, hy, hz⟩
  rw [toModSerN5_of_toModSer5 (show toModSer5 ((diskSpec .P2).xPS - (diskSpec .P2).yPS - (diskSpec .P2).zPS) = diskX5 .P2 - diskY5 .P2 - diskZ5 .P2 by simp only [map_sub, hx, hy, hz])]
  apply modSerN_eq_of_coeff; decide +kernel


private def p2Base49 (B : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (h7BaseDiv0BaseAlt5 B .P2) + h7TinyBaseAlt49 B .P2 y

private def p2Tiny49 (B : Disk11) (m49 : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  h7TinyBaseAlt49 .P2 B m49 - h7TinyBaseAlt49 .P0 B m49

private def p2Off49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (h7BaseDiv0BaseOffset5 .P2) + h7TinyBaseOffset49 .P2 y

private def p2H1_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  -globalQ1Disk49 .P2 y +
  log7Mod49 ((mod5To49 (p2_pU1_2.coeff 0) + 7 * mod5To49 (p2_pU1_2.coeff 1) * y) *
    (mod5To49 (p2_qU1_2.coeff 0) + 7 * mod5To49 (p2_qU1_2.coeff 1) * y)⁻¹) +
  9 * p2Off49 y + 9 * p2Base49 .P1 y + 4 * p2Base49 .P3 y + 3 * p2Base49 .P4 y +
  3 * p2Base49 .P5 y + p2Base49 .P6 y + 3 * p2Base49 .V3 y +
  3 * (p2Tiny49 .P3 (henselM49 (t2P2_m4 0) (t2P2_s5 0) y) +
       p2Tiny49 .P5 (henselM49 (t2P2_m4 1) (t2P2_s5 1) y) +
       p2Tiny49 .V3 (henselM49 (t2P2_m4 2) (t2P2_s5 2) y)) +
  p2Tiny49 .P3 (henselM49 0 tanP2_s5_1 y) +
  p2Tiny49 .P6 (henselM49 0 tanP2_s5_2 y)

private def p2H2_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  -globalQ2Disk49 .P2 y +
  log7Mod49 ((mod5To49 (p2_pU2_2.coeff 0) + 7 * mod5To49 (p2_pU2_2.coeff 1) * y) *
    (mod5To49 (p2_qU2_2.coeff 0) + 7 * mod5To49 (p2_qU2_2.coeff 1) * y)⁻¹) -
  p2Base49 .P1 y + p2Base49 .P4 y - p2Base49 .P5 y + 2 * p2Base49 .P6 y +
  (p2Tiny49 .P4 (henselM49 (t3P2_m4 0) (t3P2_s5 0) y) +
   p2Tiny49 .P6 (henselM49 (t3P2_m4 1) (t3P2_s5 1) y) +
   p2Tiny49 .V3 (henselM49 (t3P2_m4 2) (t3P2_s5 2) y)) -
  (p2Tiny49 .P3 (henselM49 (t2P2_m4 0) (t2P2_s5 0) y) +
   p2Tiny49 .P5 (henselM49 (t2P2_m4 1) (t2P2_s5 1) y) +
   p2Tiny49 .V3 (henselM49 (t2P2_m4 2) (t2P2_s5 2) y))

private lemma p2_uniq_mod49 (y : ZMod (7 ^ 2)) (h : p2H1_49 y = 0 ∧ 3 * p2H2_49 y = 0) : mod49To7 y = 0 := by
  revert y h; decide +kernel

private lemma p2_g1_mod49 : 3 * p2H2_49 1 - 3 * p2H2_49 (-1) = 7 * (2 * (4 : ZMod (7 ^ 2))) := by
  decide +kernel


private lemma p2_H1_zero (m : ℤ_[7]) (hm : m ≠ 0) (T2_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2))
    (h1 : qcH1 .P2 m T2_div hT2.deg = 0) :
    p2H1_49 (mod5To49 (PadicInt.toZModPow 5 m)) = 0 := by
  rcases t2P2_cert with ⟨vA2, hM2, m0_2, h0_2, h1_2, hfA2_5, hm4_2, hs5_2, _, _, hT2_all⟩
  rcases tanP2_cert m with ⟨m1_t, m2_t, hd_tan, hv_tan, hm1_4, hm2_4⟩
  let fA2 := chowMovingF 0 (t2PwPS .P2 0) vA2 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P2_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P2_b s)) hM2
  rcases toModSer5_coords .P2 with ⟨hx5, hy5, hz5⟩
  let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS
  let f2P0PS := Stage2.evalV 3 fA2 1 0 0
  let hessPS := qcHessPrim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS
  let dxPS := qfDx (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS
  let l1PS := (diskSpec .P2).xPS + (diskSpec .P2).yPS + (diskSpec .P2).zPS
  let l0PS := lineL0 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS
  have hf2Q_5 : toModSer5 f2QPS = p2_f2Q_5 := by
    dsimp only [f2QPS]; rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P2_fA5 from funext hfA2_5, hx5, hy5, hz5]; decide +kernel
  have hf2P0_5 : toModSer5 f2P0PS = p2_f2P0_5 := by
    dsimp only [f2P0PS]; rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P2_fA5 from funext hfA2_5, map_one, map_zero]; decide +kernel
  have hhess_5 : toModSer5 hessPS = p2_hess_5 := by
    simp only [hessPS, qcHessPrim, map_add, map_sub, map_mul, map_pow, map_ofNat, hx5, hy5, hz5]; decide +kernel
  have hdx_5 : toModSer5 dxPS = p2_dx_5 := by
    simp only [dxPS, qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat, hx5, hy5, hz5]; decide +kernel
  have hL1_5 : toModSer5 l1PS = p2_l1_5 := by
    simp only [l1PS, map_add, hx5, hy5, hz5]; decide +kernel
  have hL0_5 : toModSer5 l0PS = p2_l0_5 := by
    simp only [l0PS, lineL0, map_add, map_mul, map_ofNat, hy5, hz5]; decide +kernel
  rcases certify_divXPowPS_N (k := 3) (M := 2) (by omega) (by omega) _ p2_f4_Q4 p2_f4_Q4_eq (by decide) p2_f4_M5 p2_f4_M5_eq (by decide) with
    ⟨hf4_lt, hqF4_u, hqF4_M2, _, hf4_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p2_z_Q2 p2_z_Q2_eq (by decide) p2_z_M5 p2_z_M5_eq (by decide) with
    ⟨hz_lt, hqZ_u, hqZ_M4, _, hz_ev⟩
  let qF4 := divXPowPS 3 _ hf4_lt
  let qZ := divXPowPS 1 _ hz_lt
  let pU1 := f2P0PS ^ 3 * qF4 ^ 3 * dxPS * l0PS ^ 13
  let qU1 := f2QPS ^ 3 * qZ ^ 9 * hessPS * l1PS ^ 4
  have hpU1_M2 : toModSerN 2 pU1 = p2_pU1_2 := by
    dsimp only [pU1, qF4]
    simp only [map_mul, map_pow, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf2P0_5),
      hqF4_M2, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hdx_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hL0_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU1_M2 : toModSerN 2 qU1 = p2_qU1_2 := by
    dsimp only [qU1, qZ]
    simp only [map_mul, map_pow, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf2Q_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 4) hqZ_M4,
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hhess_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hL1_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU1_u : PadicInt.toZMod (PowerSeries.constantCoeff pU1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU1) = p2_pU1_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hpU1_M2
    rw [hc]; decide
  have hqU1_u : PadicInt.toZMod (PowerSeries.constantCoeff qU1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU1) = p2_qU1_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hqU1_M2
    rw [hc]; decide
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let p := diskParam .P2 m
  have hne_u : ∀ (q : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0 →
      (ev q : ℚ_[7]) ≠ 0 := fun q hq h0 =>
    hq (by rw [← toZMod_evalPS (dvd_mul_right 7 m) q, PadicInt.coe_eq_zero.mp h0, map_zero])
  have hf2Q_u : PadicInt.toZMod (PowerSeries.constantCoeff f2QPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2QPS).c0 ≠ 0; rw [hf2Q_5]; decide
  have hf2P0_u : PadicInt.toZMod (PowerSeries.constantCoeff f2P0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2P0PS).c0 ≠ 0; rw [hf2P0_5]; decide
  have hhess_u : PadicInt.toZMod (PowerSeries.constantCoeff hessPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 hessPS).c0 ≠ 0; rw [hhess_5]; decide
  have hdx_u : PadicInt.toZMod (PowerSeries.constantCoeff dxPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 dxPS).c0 ≠ 0; rw [hdx_5]; decide
  have hl0_u : PadicInt.toZMod (PowerSeries.constantCoeff l0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 l0PS).c0 ≠ 0; rw [hL0_5]; decide
  have hf2Q_ne := hne_u f2QPS hf2Q_u; have hf2P0_ne := hne_u f2P0PS hf2P0_u
  have hhess_ne := hne_u hessPS hhess_u; have hdx_ne := hne_u dxPS hdx_u; have hl0_ne := hne_u l0PS hl0_u
  have hqF4_ne := hne_u qF4 hqF4_u; have hqZ_ne := hne_u qZ hqZ_u
  have hl1_ne : ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P2 m
  have h7m_ne : ((7 * m : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
  rcases hT2_all m hm T2_div hT2 hf2Q_ne hf2P0_ne with ⟨_, hd_T2, hv_T2⟩
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .P2 .P1 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .P2 .P4 (by decide) (by decide) m
  have hd_3T2 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_T2
  have hd_3P1 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P1
  have hd_3P4 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P4
  have hd_a := disjoint_support_sub hd_3T2 hd_tan
  have hd_b := disjoint_support_add hd_a hd_3P1
  have h1' := h1; unfold qcH1 at h1'
  rw [Eclean1Q7_eq, h7LocQ7_add_right hd_b hd_3P4, h7LocQ7_add_right hd_a hd_3P1,
    h7LocQ7_sub_right hd_3T2 hd_tan, h7LocQ7_zsmul_right 3 hd_T2,
    h7LocQ7_zsmul_right 3 hd_P1, h7LocQ7_zsmul_right 3 hd_P4, hv_T2, hv_tan] at h1'
  have hlog_comb :
      -3 * log7 (((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7])) +
      log7 (qcPsi1Q7 .P2 m) =
      log7 ((ev pU1 : ℚ_[7]) / (ev qU1 : ℚ_[7])) := by
    have hL1_ev : ev l1PS = p.1 + p.2.1 + p.2.2 := by simp only [ev, p, l1PS, map_add]; rfl
    have hL1_coe : ((ev l1PS : ℤ_[7]) : ℚ_[7]) = (p.1 : ℚ_[7]) + p.2.1 + p.2.2 := by rw [hL1_ev]; simp
    have hPsi1N : ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (qcF4Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) ^ 3 *
        (ev dxPS : ℚ_[7]) * (ev l0PS : ℚ_[7]) ^ 13 := by
      have h : qcPsi1Num p.1 p.2.1 p.2.2 =
          (ev (qcF4Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS)) ^ 3 * ev dxPS * (ev l0PS) ^ 13 := by
        simp only [ev, p, qcPsi1Num, qcF4Prim, dxPS, qfDx, lineL0, l0PS, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow]
    have hPsi1D : ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (diskSpec .P2).zPS : ℚ_[7]) ^ 9 * (ev hessPS : ℚ_[7]) * ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 13 := by
      have h : qcPsi1Den p.1 p.2.1 p.2.2 = (ev (diskSpec .P2).zPS) ^ 9 * ev hessPS * (p.1 + p.2.1 + p.2.2) ^ 13 := by
        simp only [ev, p, qcPsi1Den, hessPS, qcHessPrim, lineL1, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow]; simp
    have hA_ne : ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf2Q_ne (pow_ne_zero 3 hl1_ne)) hf2P0_ne
    have hD_ne : qcPsi1Q7 .P2 m ≠ 0 := by
      unfold qcPsi1Q7; dsimp only; change ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0
      rw [hPsi1N, hPsi1D, show ev (qcF4Prim _ _ _) = (7 * m) ^ 3 * ev qF4 from hf4_ev m, show ev (diskSpec .P2).zPS = (7 * m) ^ 1 * ev qZ from hz_ev m]
      simp only [PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (pow_ne_zero 3 h7m_ne) hqF4_ne)) hdx_ne) (pow_ne_zero 13 hl0_ne))
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 9 (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqZ_ne)) hhess_ne) (pow_ne_zero 13 hl1_ne))
    have hpow3 : ∀ (x : ℚ_[7]), x ≠ 0 → -3 * log7 x = log7 (x ^ (-3 : ℤ)) := fun x hx => by rw [log7_zpow hx (-3)]; norm_num
    rw [hpow3 _ hA_ne, ← log7_mul (zpow_ne_zero (-3) hA_ne) hD_ne]
    congr 1; unfold qcPsi1Q7; dsimp only
    change ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3 / (ev f2P0PS : ℚ_[7])) ^ (-3 : ℤ) *
      (((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) = _
    rw [hPsi1N, hPsi1D, show ev (qcF4Prim _ _ _) = (7 * m) ^ 3 * ev qF4 from hf4_ev m,
      show ev (diskSpec .P2).zPS = (7 * m) ^ 1 * ev qZ from hz_ev m]
    simp only [pU1, qU1, map_mul, map_pow, PadicInt.coe_mul, PadicInt.coe_pow, hL1_coe]
    exact (by
      intro v7m vl1 vf2Q vf2P0 vl0 vqF4 vqZ vHess vDx
        (h1 : v7m ≠ 0) (h2 : vl1 ≠ 0) (h3 : vf2Q ≠ 0) (h4 : vf2P0 ≠ 0) (h5 : vl0 ≠ 0)
        (h6 : vqF4 ≠ 0) (h7 : vqZ ≠ 0) (h8 : vHess ≠ 0) (h9 : vDx ≠ 0)
      simp only [zpow_neg, zpow_ofNat]; field_simp :
      ∀ (v7m vl1 vf2Q vf2P0 vl0 vqF4 vqZ vHess vDx : ℚ_[7]),
        v7m ≠ 0 → vl1 ≠ 0 → vf2Q ≠ 0 → vf2P0 ≠ 0 → vl0 ≠ 0 → vqF4 ≠ 0 → vqZ ≠ 0 → vHess ≠ 0 → vDx ≠ 0 →
        ((vf2Q / vl1 ^ 3 / vf2P0) ^ (-3 : ℤ)) *
        (((v7m ^ 3 * vqF4) ^ 3 * vDx * vl0 ^ 13) / ((v7m ^ 1 * vqZ) ^ 9 * vHess * vl1 ^ 13)) =
        (vf2P0 ^ 3 * vqF4 ^ 3 * vDx * vl0 ^ 13) / (vf2Q ^ 3 * vqZ ^ 9 * vHess * vl1 ^ 4))
      _ _ _ _ _ _ _ _ _ h7m_ne hl1_ne hf2Q_ne hf2P0_ne hl0_ne hqF4_ne hqZ_ne hhess_ne hdx_ne
  have h0 := congrArg (fun x => mod5To49 (PadicInt.toZModPow 5 x)) h1'
  rw [map_zero, map_zero] at h0; rw [← h0]
  let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P2_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
  have hmT2 : ∀ j : Fin 3, mod5To49 (PadicInt.toZModPow 5 (mB2 j)) =
      henselM49 (t2P2_m4 j) (t2P2_s5 j) (mod5To49 (PadicInt.toZModPow 5 m)) := fun j =>
    mod5To49_hensel_root 3 (t2P2_B3 j) fA2 (m0_2 j) (h0_2 j) (h1_2 j) (t2P2_m4 j) (t2P2_s5 j) (hm4_2 j) (hs5_2 j) m
  have hmT1 := mod5To49_eq_henselM49 hm1_4
  have hmT2' := mod5To49_eq_henselM49 hm2_4
  have hcomb_eq : mod5To49 (PadicInt.toZModPow 5 (
      -trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P2 m))) +
      log7 ((ev pU1 : ℚ_[7]) / (ev qU1 : ℚ_[7])) +
      9 * h7LocQ7 (ptDiv0Q7 .P2 m) baseOffsetQ7 +
      9 * h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P1) +
      4 * h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P3) +
      3 * h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P4) +
      3 * h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P5) +
      h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P6) +
      3 * h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .V3) +
      3 * ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P2 m) ⟨tinyDiv [(t2P2_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩ +
      h7LocQ7 (ptDiv0Q7 .P2 m) ⟨tinyDiv [(.P3, m1_t, 0)], degDiv_tinyDiv _⟩ +
      h7LocQ7 (ptDiv0Q7 .P2 m) ⟨tinyDiv [(.P6, m2_t, 0)], degDiv_tinyDiv _⟩)) =
      p2H1_49 (mod5To49 (PadicInt.toZModPow 5 m)) := by
    dsimp only [ev]
    simp only [map_add, map_neg, map_mul, map_ofNat, Fin.sum_univ_three,
      toZModPow5_trueGlobalQ1_disk, mod5To49_globalQ1Disk5,
      mod5To49_log7_unit_div_N2 hpU1_u hqU1_u hpU1_M2 hqU1_M2,
      toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To49_h7TinyBaseOffset5,
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P2 .P1 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P2 .P3 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P2 .P4 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P2 .P5 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P2 .P6 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P2 .V3 (by decide) (by decide),
      mod5To49_h7TinyBaseAlt5]
    rw [mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P2 (t2P2_B3 0) (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P2 (t2P2_B3 1) (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P2 (t2P2_B3 2) (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P2 .P3 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P2 .P6 (by decide) (by decide),
      hmT2 0, hmT2 1, hmT2 2, hmT1, hmT2']
    rw [show t2P2_B3 0 = .P3 from rfl, show t2P2_B3 1 = .P5 from rfl, show t2P2_B3 2 = .V3 from rfl]
    unfold p2H1_49 p2Base49 p2Tiny49 p2Off49; ring
  rw [← hcomb_eq]; congr 2
  dsimp only [ev, p, f2QPS, f2P0PS, fA2] at hlog_comb ⊢
  simp only [List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Fin.sum_univ_three, Int.cast_ofNat, Nat.cast_zero]
  rw [show baseAltQ7 (t2P2_B3 0) = baseAltQ7 .P3 from rfl, show baseAltQ7 (t2P2_B3 1) = baseAltQ7 .P5 from rfl,
    show baseAltQ7 (t2P2_B3 2) = baseAltQ7 .V3 from rfl]
  linear_combination -hlog_comb


private lemma p2_c0_zero
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (T2_0 T3_0 : Stage2.Div ℚ_[7])
    (hT2_0 : IsChowWDiv 3 T2_0 (t2DenW (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2))
    (hT3_0 : IsChowWDiv 4 T3_0 (qcT3DenW (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2))
    (hfA20_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P2_fA0Q)
    (hfA30_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P2_fA0Q)
    (hdiv20_all : let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2);
      ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q = (([] : List (Fin 4)).map (RLineF ℚ_[7])).sum + ([(.P1, 4), (.P4, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum + T2_0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t2P2_B3 j) (m0_2 j))) 1)
    (hdiv30_all : let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3);
      ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q = ([0].map (RLineF ℚ_[7])).sum + ([(.P1, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum + T3_0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t3P2_B3 j) (m0_3 j))) 1)
    (q3Q qG5 qF4 qZ : PowerSeries ℤ_[7])
    (hq3Q_c0 : ((PowerSeries.constantCoeff q3Q : ℤ_[7]) : ℚ_[7]) = (p2_f3Q_Q2.coeff ⟨1, by omega⟩ : ℚ_[7]))
    (hqG5_c0 : ((PowerSeries.constantCoeff qG5 : ℤ_[7]) : ℚ_[7]) = (p2_g5_Q6.coeff ⟨5, by omega⟩ : ℚ_[7]))
    (hqF4_c0 : ((PowerSeries.constantCoeff qF4 : ℤ_[7]) : ℚ_[7]) = (p2_f4_Q4.coeff ⟨3, by omega⟩ : ℚ_[7]))
    (hqZ_c0 : ((PowerSeries.constantCoeff qZ : ℤ_[7]) : ℚ_[7]) = (p2_z_Q2.coeff ⟨1, by omega⟩ : ℚ_[7])) :
    let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS
    let f2P0PS := Stage2.evalV 3 fA2 1 0 0
    let f3P0PS := Stage2.evalV 3 fA3 1 0 0
    let xmzPS := (diskSpec .P2).xPS - (diskSpec .P2).zPS
    let l1PS := (diskSpec .P2).xPS + (diskSpec .P2).yPS + (diskSpec .P2).zPS
    let pU2 := -(f3P0PS * f2QPS * qG5 * l1PS)
    let qU2 := q3Q * f2P0PS * qF4 * xmzPS * qZ
    (3 : ℤ_[7]) * (
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P2 0))) +
      log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) -
      h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 .P1) +
      h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 .P4) -
      h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 .P5) +
      2 * h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 .P6) +
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P2) ⟨tinyDiv [(t3P2_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P2) ⟨tinyDiv [(t2P2_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) = 0 := by
  intro f2QPS f2P0PS f3P0PS xmzPS l1PS pU2 qU2
  rcases hdiv20_all with ⟨hf20_ne, hdiv20⟩
  rcases hdiv30_all with ⟨hf30_ne, hdiv30⟩
  have h30_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P2_fA0Q ≠ 0 := hfA30_rat ▸ hf30_ne
  have h20_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P2_fA0Q ≠ 0 := hfA20_rat ▸ hf20_ne
  have hA_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P2_F) ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨(3, 0, 0), by decide⟩; simp [Stage2.mapV, zrA_P2_F, mkV3] at h
  have hB_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P2_F) ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨(2, 1, 0), by decide⟩; simp [Stage2.mapV, zrB_P2_F, mkV3] at h
  have hL1_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (1 : ℚ) 1 1) ≠ 0 := by
    convert L1_V1_Q7_ne; unfold L1_V1_b; rw [mapV_linFormV1]; simp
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
  rcases p2_uConst_lead h30_ne h20_ne hA_ne hB_ne hL1_ne hZ_ne hY2_ne hXmZ_ne hXmYmZ_ne with ⟨h30_lead, _, hlead⟩
  have hE0_P2 : T3_0 (Stage2.ptPlace (diskParamPt .P2 0)) ≤ 1 := by
    have hdiv30_eq : Stage2.divHom 3 _ hf30_ne = Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P2_fA0Q) h30_ne :=
      divHom_eq_of_eq hfA30_rat hf30_ne h30_ne
    have hdiv30_P2 : Stage2.divHom 3 _ hf30_ne (Stage2.ptPlace (diskParamPt .P2 0)) = 1 := by
      rw [hdiv30_eq]
      have hord : Stage2.ordAt (Stage2.ptPlace (diskParamPt .P2 0)) (Stage2.toFuncFieldUnit 3 _ h30_ne) = -2 := by
        rw [ordAt_ptPlace_eq_ptLaurentEmb_order, h30_lead.2.1]
      have hhz : Stage2.H_Z ℚ_[7] (Stage2.ptPlace (diskParamPt .P2 0)) = 1 := by
        rw [Stage2.H_Z, ← ptPlace_P0, ← ptPlace_P1, ← ptPlace_P2,
          ← diskParamPt_P0_zero, ← diskParamPt_P1_zero, ← diskParamPt_P2_zero]
        simp only [Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .P0 0) from fun h => by have := (ptPlace_diskParamPt_inj h).1; cases this),
          Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .P1 0) from fun h => by have := (ptPlace_diskParamPt_inj h).1; cases this)]
        norm_num
      unfold Stage2.divHom; simp only [Finsupp.add_apply, Finsupp.smul_apply, Stage2.divFuncRaw_apply, hord, hhz]; norm_num
    have hR0 : (((([0] : List (Fin 4)).map (RLineF ℚ_[7])).sum + ([(Disk11.P1, (2 : ℤ))].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum : Stage2.Div ℚ_[7])) (Stage2.ptPlace (diskParamPt .P2 0)) = 0 :=
      Finsupp.notMem_support_iff.mp (notMem_R_eff_pt [0] [(.P1, 2)] .P2 0 (by decide))
    have hS0 : (∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t3P2_B3 j) (m0_3 j))) (1 : ℤ)) (Stage2.ptPlace (diskParamPt .P2 0)) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Finsupp.add_apply, t3P2_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .P4 (m0_3 0)) from fun h => by have := (ptPlace_diskParamPt_inj h).1; cases this),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .P6 (m0_3 1)) from fun h => by have := (ptPlace_diskParamPt_inj h).1; cases this),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .V3 (m0_3 2)) from fun h => by have := (ptPlace_diskParamPt_inj h).1; cases this), add_zero]
    have hev := congrArg (fun D : Stage2.Div ℚ_[7] => D (Stage2.ptPlace (diskParamPt .P2 0))) hdiv30
    rw [hdiv30_P2, Finsupp.add_apply, Finsupp.add_apply, hR0, hS0, zero_add, add_zero] at hev
    omega
  have hAZ_eq : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P2_F) =
      Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P2_F) := by funext e; simp [Stage2.mapV]
  have hBZ_eq : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrB_P2_F) =
      Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P2_F) := by funext e; simp [Stage2.mapV]
  have hdivA := zrA_P2_divHom T3_0 hT3_0 hE0_P2 (hAZ_eq.symm ▸ hA_ne)
  have hdivB := zrB_P2_divHom T2_0 hT2_0 (hBZ_eq.symm ▸ hB_ne)
  let u :=
    (Stage2.toFuncFieldUnit 3 _ h30_ne) ^ (3 : ℤ) *
    (Stage2.toFuncFieldUnit 3 _ hA_ne) ^ (-3 : ℤ) *
    (Stage2.toFuncFieldUnit 3 _ hB_ne) ^ (3 : ℤ) *
    (Stage2.toFuncFieldUnit 3 _ h20_ne) ^ (-3 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hL1_ne) ^ (-3 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hZ_ne) ^ (-12 : ℤ) *
    (Stage2.toFuncFieldUnit 2 _ hY2_ne) ^ (7 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hXmZ_ne) ^ (-2 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hXmYmZ_ne) ^ (3 : ℤ)
  have hdiv_u : Stage2.divFunc u =
      ((-17 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P4) + (-2 : ℤ) • (baseAltQ7 .P3 - baseAltQ7 .P5)) -
      (3 : ℤ) • baseAltQ7 .P1 + (3 : ℤ) • baseAltQ7 .P4 - (3 : ℤ) • baseAltQ7 .P5 + (6 : ℤ) • baseAltQ7 .P6 +
      (3 : ℤ) • ∑ j : Fin 3, ⟨tinyDiv [(t3P2_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      (3 : ℤ) • ∑ j : Fin 3, ⟨tinyDiv [(t2P2_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
    apply Subtype.ext; change Stage2.divFuncRaw u = _
    simp only [u, Stage2.divFuncRaw_mul, divFuncRaw_zpow, divFuncRaw_toFuncFieldUnit_eq]
    have hdiv30' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P2_fA0Q) h30_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3)) hf30_ne := by congr 1; exact hfA30_rat.symm
    have hdiv20' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P2_fA0Q) h20_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2)) hf20_ne := by congr 1; exact hfA20_rat.symm
    have hdivA' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P2_F)) hA_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P2_F)) (hAZ_eq.symm ▸ hA_ne) := by congr 1
    have hdivB' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P2_F)) hB_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrB_P2_F)) (hBZ_eq.symm ▸ hB_ne) := by congr 1
    have hdivL1' : Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (1 : ℚ) 1 1)) hL1_ne = D0_altQ7 + RLineF ℚ_[7] 0 := by
      have h1 : Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (1 : ℚ) 1 1)) hL1_ne = Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne := by congr 1
      rw [h1]; unfold D0_altQ7; abel
    rw [hdiv30', hdiv30, hdiv20', hdiv20, hdivA', hdivA, hdivB', hdivB, hdivL1',
      divHom_Z_Q7_occ hZ_ne, divHom_Y2mXZ_Q7_occ hY2_ne, divHom_XmZ_Q7_occ hXmZ_ne, divHom_XmYmZ_Q7_occ hXmYmZ_ne]
    ext pl
    simp only [Fin.sum_univ_three, AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul,
      baseAltQ7, tinyDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      t3P2_B3, t2P2_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      smul_eq_mul, add_zero, zero_add]
    ring
  have hloc_u : h7LocQ7 (baseDiv0Q7 .P2) (Stage2.divFunc u) =
      -3 * trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P2 0))) -
      3 * h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 .P1) +
      3 * h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 .P4) -
      3 * h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 .P5) +
      6 * h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 .P6) +
      3 * ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P2) ⟨tinyDiv [(t3P2_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      3 * ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P2) ⟨tinyDiv [(t2P2_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
    have hdB : ∀ (B : Disk11), B ≠ .P2 → B ≠ .P0 → Disjoint (baseDiv0Q7 .P2).1.support (baseAltQ7 B).1.support :=
      fun B h2 h0 => disjoint_ptDiv0Q7_baseAltQ7 .P2 B h2.symm h0 0
    have hdT : ∀ (B : Disk11) (x : ℤ_[7]), B ≠ .P2 → B ≠ .P0 → Disjoint (baseDiv0Q7 .P2).1.support (tinyDiv [(B, x, 0)]).support :=
      fun B x h2 h0 => disjoint_ptDiv0Q7_tinyDiv1 .P2 B h2 h0 0 x
    have hd_EP2 : Disjoint (baseDiv0Q7 .P2).1.support
        ((-17 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P4) + (-2 : ℤ) • (baseAltQ7 .P3 - baseAltQ7 .P5)).1.support :=
      disjoint_support_add
        (Disjoint.mono_right (support_zsmul_subset (-17 : ℤ) _) (disjoint_support_sub (hdB .P1 (by decide) (by decide)) (hdB .P4 (by decide) (by decide))))
        (Disjoint.mono_right (support_zsmul_subset (-2 : ℤ) _) (disjoint_support_sub (hdB .P3 (by decide) (by decide)) (hdB .P5 (by decide) (by decide))))
    have hd_t3 : Disjoint (baseDiv0Q7 .P2).1.support (∑ j : Fin 3, (⟨tinyDiv [(t3P2_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7])).1.support := by
      rw [Fin.sum_univ_three]
      exact disjoint_support_add (disjoint_support_add (hdT (t3P2_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P2_B3 1) (m0_3 1) (by decide) (by decide))) (hdT (t3P2_B3 2) (m0_3 2) (by decide) (by decide))
    have hd_t2 : Disjoint (baseDiv0Q7 .P2).1.support (∑ j : Fin 3, (⟨tinyDiv [(t2P2_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7])).1.support := by
      rw [Fin.sum_univ_three]
      exact disjoint_support_add (disjoint_support_add (hdT (t2P2_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P2_B3 1) (m0_2 1) (by decide) (by decide))) (hdT (t2P2_B3 2) (m0_2 2) (by decide) (by decide))
    rw [hdiv_u]
    have h1 := disjoint_support_sub hd_EP2 (Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) (hdB .P1 (by decide) (by decide)))
    have h2 := disjoint_support_add h1 (Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) (hdB .P4 (by decide) (by decide)))
    have h3 := disjoint_support_sub h2 (Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) (hdB .P5 (by decide) (by decide)))
    have h4 := disjoint_support_add h3 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdB .P6 (by decide) (by decide)))
    have h5 := disjoint_support_add h4 (Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_t3)
    rw [h7LocQ7_sub_right h5 (Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_t2),
      h7LocQ7_add_right h4 (Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_t3),
      h7LocQ7_add_right h3 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdB .P6 (by decide) (by decide))),
      h7LocQ7_sub_right h2 (Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) (hdB .P5 (by decide) (by decide))),
      h7LocQ7_add_right h1 (Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) (hdB .P4 (by decide) (by decide))),
      h7LocQ7_sub_right hd_EP2 (Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) (hdB .P1 (by decide) (by decide))),
      h7LocQ7_zsmul_right 3 hd_t2, h7LocQ7_zsmul_right 3 hd_t3,
      h7LocQ7_zsmul_right 6 (hdB .P6 (by decide) (by decide)), h7LocQ7_zsmul_right 3 (hdB .P5 (by decide) (by decide)),
      h7LocQ7_zsmul_right 3 (hdB .P4 (by decide) (by decide)), h7LocQ7_zsmul_right 3 (hdB .P1 (by decide) (by decide))]
    have hG2 := trueGlobalQ2_P2_eq
    have hEP2_eq : (-17 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P4) + (-2 : ℤ) • (baseAltQ7 .P3 - baseAltQ7 .P5) =
        (-17 : ℤ) • (baseDiv0Q7 .P1 - baseDiv0Q7 .P4) + (-2 : ℤ) • (baseDiv0Q7 .P3 - baseDiv0Q7 .P5) := by
      apply Subtype.ext; ext v
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, baseAltQ7, baseDiv0Q7,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    have hsum3 : h7LocQ7 (baseDiv0Q7 .P2) (∑ j : Fin 3, ⟨tinyDiv [(t3P2_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) =
        ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P2) ⟨tinyDiv [(t3P2_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three,
        h7LocQ7_add_right (disjoint_support_add (hdT (t3P2_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P2_B3 1) (m0_3 1) (by decide) (by decide))) (hdT (t3P2_B3 2) (m0_3 2) (by decide) (by decide)),
        h7LocQ7_add_right (hdT (t3P2_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P2_B3 1) (m0_3 1) (by decide) (by decide))]
    have hsum2 : h7LocQ7 (baseDiv0Q7 .P2) (∑ j : Fin 3, ⟨tinyDiv [(t2P2_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) =
        ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P2) ⟨tinyDiv [(t2P2_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three,
        h7LocQ7_add_right (disjoint_support_add (hdT (t2P2_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P2_B3 1) (m0_2 1) (by decide) (by decide))) (hdT (t2P2_B3 2) (m0_2 2) (by decide) (by decide)),
        h7LocQ7_add_right (hdT (t2P2_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P2_B3 1) (m0_2 1) (by decide) (by decide))]
    rw [hEP2_eq, hsum3, hsum2]; push_cast; linear_combination hG2
  have hpq0 : ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) = (-1 : ℚ_[7]) / 5 := by
    have hev0 : ∀ p : PowerSeries ℤ_[7], evalPS 0 (dvd_zero 7) p = PowerSeries.constantCoeff p := fun p => evalPSFun_zero_arg p
    rw [hev0 pU2, hev0 qU2]
    have hP2c0 : algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P2).xPS) = 1 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P2).yPS) = 1 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P2).zPS) = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P2).coeff0_coords.1]; simp [diskSpec]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P2).coeff0_coords.2.1]; simp [diskSpec]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P2).coeff0_coords.2.2]; simp [diskSpec]
    have hf3P0_0 : ((PowerSeries.constantCoeff f3P0PS : ℤ_[7]) : ℚ_[7]) = -1 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA3 1 0 0)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA30_rat, map_one, map_zero, map_one, map_zero,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t3P2_fA0Q 1 0 0 = -1)
    have hf2P0_0 : ((PowerSeries.constantCoeff f2P0PS : ℤ_[7]) : ℚ_[7]) = 5 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA2 1 0 0)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA20_rat, map_one, map_zero, map_one, map_zero,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P2_fA0Q 1 0 0 = 5)
    have hf2Q_0 : ((PowerSeries.constantCoeff f2QPS : ℤ_[7]) : ℚ_[7]) = -4 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA2 _ _ _)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA20_rat, hP2c0.1, hP2c0.2.1, hP2c0.2.2,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P2_fA0Q 1 1 0 = -4)
    have hxmz_0 : ((PowerSeries.constantCoeff xmzPS : ℤ_[7]) : ℚ_[7]) = 1 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff xmzPS) = 1
      simp only [xmzPS, map_sub, hP2c0.1, hP2c0.2.2]; norm_num
    have hl1_0 : ((PowerSeries.constantCoeff l1PS : ℤ_[7]) : ℚ_[7]) = 2 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff l1PS) = 2
      simp only [l1PS, map_add, hP2c0.1, hP2c0.2.1, hP2c0.2.2]; norm_num
    simp only [pU2, qU2, map_neg, map_mul, PadicInt.coe_neg, PadicInt.coe_mul, hf3P0_0, hf2Q_0, hqG5_c0, hl1_0,
      hq3Q_c0, hf2P0_0, hqF4_c0, hxmz_0, hqZ_c0]
    norm_num [p2_f3Q_Q2, p2_g5_Q6, p2_f4_Q4, p2_z_Q2]
  have hlog_sum : log7 (-125 : ℚ_[7]) + 3 * log7 ((-1 : ℚ_[7]) / 5) = 0 := by
    have h3 : (3 : ℤ_[7]) * log7 ((-1 : ℚ_[7]) / 5) = log7 (((-1 : ℚ_[7]) / 5) ^ (3 : ℕ)) := by
      simpa using (log7_pow (by norm_num : ((-1 : ℚ_[7]) / 5) ≠ 0) 3).symm
    rw [h3, ← log7_mul (by norm_num) (by norm_num), show (-125 : ℚ_[7]) * ((-1 : ℚ_[7]) / 5) ^ (3 : ℕ) = 1 by norm_num, log7_one]
  rw [hpq0]; linear_combination hloc_u.symm + hlead + hlog_sum


private lemma p2_H2_zero
    (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2))
    (h2 : qcH2 .P2 m T2_div T3_div hT2.deg hT3.deg = 0)
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P2_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P2_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P2_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P2_B3 j)))) ≠ 0)
    (hf2Q_5 : toModSer5 (Stage2.evalV 3 fA2 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = p2_f2Q_5)
    (hf2P0_5 : toModSer5 (Stage2.evalV 3 fA2 1 0 0) = p2_f2P0_5)
    (hf3P0_5 : toModSer5 (Stage2.evalV 3 fA3 1 0 0) = p2_f3P0_5)
    (hxmz_5 : toModSer5 ((diskSpec .P2).xPS - (diskSpec .P2).zPS) = p2_xmz_5)
    (hT2_all :
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) ≠ 0 →
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7]) ≠ 0 →
      let mB : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P2_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2P2_m4 j) (t2P2_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .P2 m).1.support (subD0Q7 3 T2_div hT2.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .P2 m) (subD0Q7 3 T2_div hT2.deg) =
        log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) /
          (((diskParam .P2 m).1 : ℚ_[7]) + (diskParam .P2 m).2.1 + (diskParam .P2 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7])) +
        ((([] : List (Fin 4)).length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P2 m) baseOffsetQ7 +
        (([] : List (Fin 4)).map (fun l => h7LocQ7 (ptDiv0Q7 .P2 m) (rlineWDiv l))).sum -
        ([(.P1, (4 : ℤ)), (.P4, 2)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 (t2P2_B3 j)) + h7LocQ7 (ptDiv0Q7 .P2 m) ⟨tinyDiv [(t2P2_B3 j, mB j, 0)], degDiv_tinyDiv _⟩))
    (hT3_all :
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) ≠ 0 →
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7]) ≠ 0 →
      let mB : Fin 3 → ℤ_[7] := fun j => m0_3 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA3 (t3P2_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3P2_m4 j) (t3P2_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .P2 m).1.support (subD0Q7 4 T3_div hT3.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .P2 m) (subD0Q7 4 T3_div hT3.deg) =
        log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) /
          (((diskParam .P2 m).1 : ℚ_[7]) + (diskParam .P2 m).2.1 + (diskParam .P2 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7])) +
        (([0].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P2 m) baseOffsetQ7 +
        ([0].map (fun l => h7LocQ7 (ptDiv0Q7 .P2 m) (rlineWDiv l))).sum -
        ([(.P1, (2 : ℤ))].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 (t3P2_B3 j)) + h7LocQ7 (ptDiv0Q7 .P2 m) ⟨tinyDiv [(t3P2_B3 j, mB j, 0)], degDiv_tinyDiv _⟩))
    (q3Q qG5 qF4 qZ : PowerSeries ℤ_[7])
    (hq3Q_u : PadicInt.toZMod (PowerSeries.constantCoeff q3Q) ≠ 0)
    (hqG5_u : PadicInt.toZMod (PowerSeries.constantCoeff qG5) ≠ 0)
    (hqF4_u : PadicInt.toZMod (PowerSeries.constantCoeff qF4) ≠ 0)
    (hqZ_u : PadicInt.toZMod (PowerSeries.constantCoeff qZ) ≠ 0)
    (h3Q_ev : evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) q3Q)
    (hg5_ev : evalPS (7 * m) (dvd_mul_right 7 m) (qcG5Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = (7 * m) ^ 5 * evalPS (7 * m) (dvd_mul_right 7 m) qG5)
    (hf4_ev : evalPS (7 * m) (dvd_mul_right 7 m) (qcF4Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = (7 * m) ^ 3 * evalPS (7 * m) (dvd_mul_right 7 m) qF4)
    (hz_ev : evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec .P2).zPS = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) qZ) :
    let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS
    let f2P0PS := Stage2.evalV 3 fA2 1 0 0
    let f3P0PS := Stage2.evalV 3 fA3 1 0 0
    let xmzPS := (diskSpec .P2).xPS - (diskSpec .P2).zPS
    let l1PS := (diskSpec .P2).xPS + (diskSpec .P2).yPS + (diskSpec .P2).zPS
    let pU2 := -(f3P0PS * f2QPS * qG5 * l1PS)
    let qU2 := q3Q * f2P0PS * qF4 * xmzPS * qZ
    let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P2_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : Fin 3 → ℤ_[7] := fun j => m0_3 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA3 (t3P2_B3 j) (m0_3 j) (h0_3 j) (h1_3 j));
    (-trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P2 m)))) +
    log7 ((evalPS (7 * m) (dvd_mul_right 7 m) pU2 : ℚ_[7]) / (evalPS (7 * m) (dvd_mul_right 7 m) qU2 : ℚ_[7])) -
    h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P1) +
    h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P4) -
    h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P5) +
    2 * h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P6) +
    (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P2 m) ⟨tinyDiv [(t3P2_B3 j, mB3 j, 0)], degDiv_tinyDiv _⟩) -
    (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P2 m) ⟨tinyDiv [(t2P2_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩) = 0 := by
  intro f2QPS f2P0PS f3P0PS xmzPS l1PS pU2 qU2 mB2 mB3
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let p := diskParam .P2 m
  have h7m_ne : ((7 * m : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
  have hne_u : ∀ (q : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0 →
      (ev q : ℚ_[7]) ≠ 0 := fun q hq h0 =>
    hq (by rw [← toZMod_evalPS (dvd_mul_right 7 m) q, PadicInt.coe_eq_zero.mp h0, map_zero])
  have hf2Q_u : PadicInt.toZMod (PowerSeries.constantCoeff f2QPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2QPS).c0 ≠ 0; rw [hf2Q_5]; decide
  have hf2P0_u : PadicInt.toZMod (PowerSeries.constantCoeff f2P0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2P0PS).c0 ≠ 0; rw [hf2P0_5]; decide
  have hf3P0_u : PadicInt.toZMod (PowerSeries.constantCoeff f3P0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f3P0PS).c0 ≠ 0; rw [hf3P0_5]; decide
  have hxmz_u : PadicInt.toZMod (PowerSeries.constantCoeff xmzPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 xmzPS).c0 ≠ 0; rw [hxmz_5]; decide
  have hf3Q_ne : (ev (Stage2.evalV 3 fA3 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) ≠ 0 := by
    rw [show ev (Stage2.evalV 3 fA3 _ _ _) = (7 * m) ^ 1 * ev q3Q from h3Q_ev, PadicInt.coe_mul, PadicInt.coe_pow]
    exact mul_ne_zero (pow_ne_zero 1 h7m_ne) (hne_u q3Q hq3Q_u)
  rcases hT2_all (hne_u f2QPS hf2Q_u) (hne_u f2P0PS hf2P0_u) with ⟨_, hd_T2, hv_T2⟩
  rcases hT3_all hf3Q_ne (hne_u f3P0PS hf3P0_u) with ⟨_, hd_T3, hv_T3⟩
  rcases h7LocQ7_ptDiv0_two_baseAlt_P2_move m hm with ⟨hd_2P2, hv_2P2⟩
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .P2 .P1 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .P2 .P4 (by decide) (by decide) m
  have hd_2P4 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P4
  have hd_a := disjoint_support_sub hd_T3 hd_T2
  have hd_b := disjoint_support_sub hd_a hd_P1
  have hd_c := disjoint_support_add hd_b hd_2P2
  have h2' := h2; unfold qcH2 at h2'
  rw [Eclean2Q7_eq, h7LocQ7_sub_right hd_c hd_2P4, h7LocQ7_add_right hd_b hd_2P2,
    h7LocQ7_sub_right hd_a hd_P1, h7LocQ7_sub_right hd_T3 hd_T2,
    h7LocQ7_zsmul_right 2 hd_P4, hv_T3, hv_T2, hv_2P2] at h2'
  have hlog_comb :
      -log7 (((ev (Stage2.evalV 3 fA3 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7])) +
      log7 (((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7])) -
      log7 (((p.1 - p.2.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7])) +
      log7 (qcPsi2Q7 .P2 m) =
      log7 ((ev pU2 : ℚ_[7]) / (ev qU2 : ℚ_[7])) := by
    have hl1_ne : ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P2 m
    have hf2Q_ne := hne_u f2QPS hf2Q_u; have hf2P0_ne := hne_u f2P0PS hf2P0_u
    have hf3P0_ne := hne_u f3P0PS hf3P0_u; have hxmz_ne := hne_u xmzPS hxmz_u
    have hq3Q_ne := hne_u q3Q hq3Q_u; have hqG5_ne := hne_u qG5 hqG5_u; have hqF4_ne := hne_u qF4 hqF4_u; have hqZ_ne := hne_u qZ hqZ_u
    have hxmyz_ne : ((p.1 - p.2.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := by
      have h : p.1 - p.2.1 - p.2.2 = ev ((diskSpec .P2).xPS - (diskSpec .P2).yPS - (diskSpec .P2).zPS) := by simp [ev, p, map_sub]; rfl
      rcases certify_divXPowPS_N (k := 2) (M := 3) (by omega) (by omega) _ p2_xmyz_Q3 p2_xmyz_Q3_eq (by decide) p2_xmyz_M5 p2_xmyz_M5_eq (by decide) with
        ⟨_, hu, _, _, hev⟩
      rw [h, show ev ((diskSpec .P2).xPS - (diskSpec .P2).yPS - (diskSpec .P2).zPS) = (7 * m) ^ 2 * ev _ from hev m, PadicInt.coe_mul, PadicInt.coe_pow]
      exact mul_ne_zero (pow_ne_zero 2 h7m_ne) (hne_u _ hu)
    have hL1_coe : ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) = (p.1 : ℚ_[7]) + p.2.1 + p.2.2 := by simp
    have hL1_ev : ev l1PS = p.1 + p.2.1 + p.2.2 := by simp only [ev, p, l1PS, map_add]; rfl
    have hp2N : ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        -((ev (qcG5Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) * ((p.1 - p.2.1 - p.2.2 : ℤ_[7]) : ℚ_[7])) := by
      have h : qcPsi2Num p.1 p.2.1 p.2.2 = -(ev (qcG5Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) * (p.1 - p.2.1 - p.2.2)) := by
        simp only [ev, p, qcPsi2Num, qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_neg, PadicInt.coe_mul]
    have hp2D : ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (qcF4Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) *
        (ev xmzPS : ℚ_[7]) * (ev (diskSpec .P2).zPS : ℚ_[7]) := by
      have h : qcPsi2Den p.1 p.2.1 p.2.2 =
          ev (qcF4Prim (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) * ev xmzPS * ev (diskSpec .P2).zPS := by
        simp only [ev, p, qcPsi2Den, qcF4Prim, xmzPS, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul]
    have hA_ne : ((ev (Stage2.evalV 3 fA3 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf3Q_ne (pow_ne_zero 3 hl1_ne)) hf3P0_ne
    have hB_ne : ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf2Q_ne (pow_ne_zero 3 hl1_ne)) hf2P0_ne
    have hC_ne : ((p.1 - p.2.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 :=
      div_ne_zero hxmyz_ne (hL1_coe.symm ▸ hl1_ne)
    have hD_ne : qcPsi2Q7 .P2 m ≠ 0 := by
      unfold qcPsi2Q7; dsimp only; change ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0
      rw [hp2N, hp2D, show ev (qcG5Prim _ _ _) = (7 * m) ^ 5 * ev qG5 from hg5_ev,
        show ev (qcF4Prim _ _ _) = (7 * m) ^ 3 * ev qF4 from hf4_ev, show ev (diskSpec .P2).zPS = (7 * m) ^ 1 * ev qZ from hz_ev]
      simp only [PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 h7m_ne) hqG5_ne) hxmyz_ne))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h7m_ne) hqF4_ne) hxmz_ne) (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqZ_ne))
    rw [sub_eq_add_neg, ← log7_inv, ← log7_inv,
      ← log7_mul (inv_ne_zero hA_ne) hB_ne,
      ← log7_mul (mul_ne_zero (inv_ne_zero hA_ne) hB_ne) (inv_ne_zero hC_ne),
      ← log7_mul (mul_ne_zero (mul_ne_zero (inv_ne_zero hA_ne) hB_ne) (inv_ne_zero hC_ne)) hD_ne]
    congr 1; unfold qcPsi2Q7; dsimp only
    change (((ev (Stage2.evalV 3 fA3 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7]))⁻¹ * _ * _ *
      (((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) = _
    rw [hp2N, hp2D, show ev (Stage2.evalV 3 fA3 _ _ _) = (7 * m) ^ 1 * ev q3Q from h3Q_ev,
      show ev (qcG5Prim _ _ _) = (7 * m) ^ 5 * ev qG5 from hg5_ev,
      show ev (qcF4Prim _ _ _) = (7 * m) ^ 3 * ev qF4 from hf4_ev, show ev (diskSpec .P2).zPS = (7 * m) ^ 1 * ev qZ from hz_ev]
    simp only [pU2, qU2, map_neg, map_mul, hL1_ev, hL1_coe, PadicInt.coe_neg, PadicInt.coe_mul, PadicInt.coe_pow]
    exact (by
      intro v7m vl1 vf2Q vf2P0 vq3Q vf3P0 vxmz vqG5 vqF4 vqZ vxmyz
        (h1 : v7m ≠ 0) (h2 : vl1 ≠ 0) (h3 : vf2Q ≠ 0) (h4 : vf2P0 ≠ 0) (h5 : vq3Q ≠ 0) (h6 : vf3P0 ≠ 0)
        (h7 : vxmz ≠ 0) (h8 : vqG5 ≠ 0) (h9 : vqF4 ≠ 0) (h10 : vqZ ≠ 0) (h11 : vxmyz ≠ 0)
      field_simp :
      ∀ (v7m vl1 vf2Q vf2P0 vq3Q vf3P0 vxmz vqG5 vqF4 vqZ vxmyz : ℚ_[7]),
        v7m ≠ 0 → vl1 ≠ 0 → vf2Q ≠ 0 → vf2P0 ≠ 0 → vq3Q ≠ 0 → vf3P0 ≠ 0 →
        vxmz ≠ 0 → vqG5 ≠ 0 → vqF4 ≠ 0 → vqZ ≠ 0 → vxmyz ≠ 0 →
        (((v7m ^ 1 * vq3Q) / vl1 ^ 3 / vf3P0)⁻¹) * (vf2Q / vl1 ^ 3 / vf2P0) * (vxmyz / vl1)⁻¹ *
        ((-(v7m ^ 5 * vqG5 * vxmyz)) / (v7m ^ 3 * vqF4 * vxmz * (v7m ^ 1 * vqZ))) =
        (-(vf3P0 * vf2Q * vqG5 * vl1)) / (vq3Q * vf2P0 * vqF4 * vxmz * vqZ))
      _ _ _ _ _ _ _ _ _ _ _ h7m_ne hl1_ne hf2Q_ne hf2P0_ne hq3Q_ne hf3P0_ne hxmz_ne hqG5_ne hqF4_ne hqZ_ne hxmyz_ne
  dsimp only [ev, p, f2QPS, f2P0PS, f3P0PS, mB2, mB3] at hlog_comb h2' ⊢
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    show rlineWDiv 0 = 0 from rfl, h7LocQ7_zero_right, add_zero, zero_add, Fin.sum_univ_three,
    Nat.cast_zero, Int.cast_ofNat] at h2' ⊢
  rw [show baseAltQ7 (t3P2_B3 0) = baseAltQ7 .P4 from rfl, show baseAltQ7 (t3P2_B3 1) = baseAltQ7 .P6 from rfl,
    show baseAltQ7 (t3P2_B3 2) = baseAltQ7 .V3 from rfl, show baseAltQ7 (t2P2_B3 0) = baseAltQ7 .P3 from rfl,
    show baseAltQ7 (t2P2_B3 1) = baseAltQ7 .P5 from rfl, show baseAltQ7 (t2P2_B3 2) = baseAltQ7 .V3 from rfl] at h2'
  linear_combination h2' - hlog_comb

private lemma p2_g2_mod49
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P2_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P2_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P2_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P2_B3 j)))) ≠ 0)
    (hm4_2 : ∀ j, PadicInt.toZModPow 4 (m0_2 j) = (t2P2_m4 j : ZMod (7 ^ 4)))
    (hs5_2 : ∀ j, toModSer5 (henselRootPSFrom 3 fA2 (t2P2_B3 j) (m0_2 j) (h0_2 j) (h1_2 j)) = t2P2_s5 j)
    (hm4_3 : ∀ j, PadicInt.toZModPow 4 (m0_3 j) = (t3P2_m4 j : ZMod (7 ^ 4)))
    (hs5_3 : ∀ j, toModSer5 (henselRootPSFrom 3 fA3 (t3P2_B3 j) (m0_3 j) (h0_3 j) (h1_3 j)) = t3P2_s5 j)
    (pU2 qU2 : PowerSeries ℤ_[7])
    (hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0)
    (hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0)
    (hpU2_M2 : toModSerN 2 pU2 = p2_pU2_2) (hqU2_M2 : toModSerN 2 qU2 = p2_qU2_2) (mm : ℤ_[7]) :
    let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P2_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : Fin 3 → ℤ_[7] := fun j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P2_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
    mod5To49 (PadicInt.toZModPow 5 ((3 : ℤ_[7]) * (
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P2 mm))) +
      log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) -
      h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 .P1) +
      h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 .P4) -
      h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 .P5) +
      2 * h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 .P6) +
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P2 mm) ⟨tinyDiv [(t3P2_B3 j, mB3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P2 mm) ⟨tinyDiv [(t2P2_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩))) =
    3 * p2H2_49 (mod5To49 (PadicInt.toZModPow 5 mm)) := by
  intro mB2 mB3
  have hm3 : ∀ j : Fin 3, mod5To49 (PadicInt.toZModPow 5 (mB3 j)) =
      henselM49 (t3P2_m4 j) (t3P2_s5 j) (mod5To49 (PadicInt.toZModPow 5 mm)) := fun j =>
    mod5To49_hensel_root 3 (t3P2_B3 j) fA3 (m0_3 j) (h0_3 j) (h1_3 j) (t3P2_m4 j) (t3P2_s5 j) (hm4_3 j) (hs5_3 j) mm
  have hm2 : ∀ j : Fin 3, mod5To49 (PadicInt.toZModPow 5 (mB2 j)) =
      henselM49 (t2P2_m4 j) (t2P2_s5 j) (mod5To49 (PadicInt.toZModPow 5 mm)) := fun j =>
    mod5To49_hensel_root 3 (t2P2_B3 j) fA2 (m0_2 j) (h0_2 j) (h1_2 j) (t2P2_m4 j) (t2P2_s5 j) (hm4_2 j) (hs5_2 j) mm
  simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, Fin.sum_univ_three,
    toZModPow5_trueGlobalQ2_disk, mod5To49_globalQ2Disk5,
    mod5To49_log7_unit_div_N2 hpU2_u hqU2_u hpU2_M2 hqU2_M2,
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P2 .P1 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P2 .P4 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P2 .P5 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P2 .P6 (by decide) (by decide),
    mod5To49_h7TinyBaseAlt5]
  rw [mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P2 (t3P2_B3 0) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P2 (t3P2_B3 1) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P2 (t3P2_B3 2) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P2 (t2P2_B3 0) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P2 (t2P2_B3 1) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P2 (t2P2_B3 2) (by decide) (by decide),
    hm3 0, hm3 1, hm3 2, hm2 0, hm2 1, hm2 2]
  rw [show t3P2_B3 0 = .P4 from rfl, show t3P2_B3 1 = .P6 from rfl, show t3P2_B3 2 = .V3 from rfl,
    show t2P2_B3 0 = .P3 from rfl, show t2P2_B3 1 = .P5 from rfl, show t2P2_B3 2 = .V3 from rfl]
  unfold p2H2_49 p2Base49 p2Tiny49; ring

private lemma p2_S2_series
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P2_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P2_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P2_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P2_B3 j)))) ≠ 0)
    (pU2 qU2 : PowerSeries ℤ_[7])
    (hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0)
    (hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0) :
    let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P2_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P2_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
    let g2 : ℤ_[7] → ℤ_[7] := fun mm =>
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P2 mm))) +
      log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) -
      h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 .P1) +
      h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 .P4) -
      h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 .P5) +
      2 * h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 .P6) +
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P2 mm) ⟨tinyDiv [(t3P2_B3 j, mB3 mm j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P2 mm) ⟨tinyDiv [(t2P2_B3 j, mB2 mm j, 0)], degDiv_tinyDiv _⟩
    let C2_0 : ℤ_[7] :=
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P2 0))) +
      log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) -
      h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 .P1) +
      h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 .P4) -
      h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 .P5) +
      2 * h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 .P6) +
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P2) ⟨tinyDiv [(t3P2_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P2) ⟨tinyDiv [(t2P2_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩
    Nonempty { S2 : QcSeries g2 // S2.c 0 = C2_0 } := by
  intro mB2 mB3 g2 C2_0
  let S_t3 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P2 mm) ⟨tinyDiv [(t3P2_B3 j, mB3 mm j, m0_3 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P2, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(t3P2_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P2 (t3P2_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_3 j)
      (henselRootPSFrom 3 fA3 (t3P2_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P2 (t3P2_B3 j) (by fin_cases j <;> decide) (m0_3 j))
  let S_t2 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P2 mm) ⟨tinyDiv [(t2P2_B3 j, mB2 mm j, m0_2 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P2, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(t2P2_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P2 (t2P2_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_2 j)
      (henselRootPSFrom 3 fA2 (t2P2_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P2 (t2P2_B3 j) (by fin_cases j <;> decide) (m0_2 j))
  let S2_var :=
    (((((((qcSeries_trueGlobalQ2_sub_base .P2).neg.add
      ((QcSeries.ofLog7UnitDiv pU2 qU2 hpU2_u hqU2_u).sub (QcSeries.const (log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])))))).sub
      (qcSeries_tiny_baseAlt_zero .P2 .P1 (by decide))).add
      (qcSeries_tiny_baseAlt_zero .P2 .P4 (by decide))).sub
      (qcSeries_tiny_baseAlt_zero .P2 .P5 (by decide))).add
      ((qcSeries_tiny_baseAlt_zero .P2 .P6 (by decide)).zsmul 2)).add
      (QcSeries.fin3Sum _ S_t3)).sub (QcSeries.fin3Sum _ S_t2)
  let S2 : QcSeries g2 := ((QcSeries.const C2_0).add S2_var).cast (by
    funext mm; dsimp only [g2, C2_0]
    have hsB : ∀ (B : Disk11) (hB2 : B ≠ .P2) (hB0 : B ≠ .P0),
        h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 B) = h7LocQ7 (baseDiv0Q7 .P2) (baseAltQ7 B) +
        h7LocQ7 ⟨tinyDiv [(.P2, mm, 0)], degDiv_tinyDiv _⟩ (baseAltQ7 B) := fun B hB2 hB0 =>
      h7LocQ7_ptDiv0_split_base_tiny .P2 mm (baseAltQ7 B) (disjoint_ptDiv0Q7_baseAltQ7 .P2 B hB2.symm hB0 0)
        (disjoint_tinyDiv1_baseAltQ7 .P2 B hB2.symm mm 0)
    have hsT : ∀ (B : Disk11) (hB2 : B ≠ .P2) (hB0 : B ≠ .P0) (mB m0 : ℤ_[7]),
        h7LocQ7 (ptDiv0Q7 .P2 mm) ⟨tinyDiv [(B, mB, 0)], degDiv_tinyDiv _⟩ =
        h7LocQ7 (ptDiv0Q7 .P2 mm) ⟨tinyDiv [(B, mB, m0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 (baseDiv0Q7 .P2) ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 ⟨tinyDiv [(.P2, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ := fun B hB2 hB0 mB m0 =>
      h7LocQ7_ptDiv0_tiny_split_m0 .P2 B hB2 hB0 mm mB m0
    simp only [
      hsB .P1 (by decide) (by decide), hsB .P4 (by decide) (by decide),
      hsB .P5 (by decide) (by decide), hsB .P6 (by decide) (by decide),
      Fin.sum_univ_three,
      hsT (t3P2_B3 0) (by decide) (by decide) (mB3 mm 0) (m0_3 0),
      hsT (t3P2_B3 1) (by decide) (by decide) (mB3 mm 1) (m0_3 1),
      hsT (t3P2_B3 2) (by decide) (by decide) (mB3 mm 2) (m0_3 2),
      hsT (t2P2_B3 0) (by decide) (by decide) (mB2 mm 0) (m0_2 0),
      hsT (t2P2_B3 1) (by decide) (by decide) (mB2 mm 1) (m0_2 1),
      hsT (t2P2_B3 2) (by decide) (by decide) (mB2 mm 2) (m0_2 2)]
    ring)
  refine ⟨⟨S2, ?_⟩⟩
  change C2_0 + S2_var.c 0 = C2_0
  have hvar0 : S2_var.c 0 = 0 := by
    rw [QcSeries.c0_eq_eval_zero]
    have htz : (⟨tinyDiv [(.P2, (0 : ℤ_[7]), 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 :=
      Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
    have htzB : ∀ (B : Disk11) (x : ℤ_[7]),
        (⟨tinyDiv [(B, x, x)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 := fun B x =>
      Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
    simp only [htz, h7LocQ7_zero_left, sub_self, neg_zero, add_zero, zero_mul, mul_zero,
      Fin.sum_univ_three, htzB, h7LocQ7_zero_right, mB2, mB3]
  rw [hvar0, add_zero]

theorem disk_P2_elim (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div T2_0 T3_0 : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P2 m).1 (diskParam .P2 m).2.1 (diskParam .P2 m).2.2))
    (hT2_0 : IsChowWDiv 3 T2_0 (t2DenW (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2))
    (hT3_0 : IsChowWDiv 4 T3_0 (qcT3DenW (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P2 0).1 (diskParam .P2 0).2.1 (diskParam .P2 0).2.2))
    (h1 : qcH1 .P2 m T2_div hT2.deg = 0)
    (h2 : qcH2 .P2 m T2_div T3_div hT2.deg hT3.deg = 0) : False := by
  classical
  have hH1_49 := p2_H1_zero m hm T2_div hT2 h1
  rcases t2P2_cert with ⟨vA2, hM2, m0_2, h0_2, h1_2, hfA2_5, hm4_2, hs5_2, hfA20_rat, hdiv20_all, hT2_all⟩
  rcases t3P2_cert with ⟨vA3, hM3, m0_3, h0_3, h1_3, hfA3_5, hm4_3, hs5_3, hfA3_Q2, hfA30_rat, hdiv30_all, hT3_all⟩
  let fA2 := chowMovingF 0 (t2PwPS .P2 0) vA2 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P2_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P2_b s)) hM2
  let fA3 := chowMovingF 0 (t3PwPS .P2 0) vA3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P2_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P2_b s)) hM3
  rcases toModSer5_coords .P2 with ⟨hx5, hy5, hz5⟩
  have hf2Q_5 : toModSer5 (Stage2.evalV 3 fA2 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = p2_f2Q_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P2_fA5 from funext hfA2_5, hx5, hy5, hz5]; decide +kernel
  have hf2P0_5 : toModSer5 (Stage2.evalV 3 fA2 1 0 0) = p2_f2P0_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P2_fA5 from funext hfA2_5, map_one, map_zero]; decide +kernel
  have hf3P0_5 : toModSer5 (Stage2.evalV 3 fA3 1 0 0) = p2_f3P0_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA3 = t3P2_fA5 from funext hfA3_5, map_one, map_zero]; decide +kernel
  have hf3Q_Q2 : toTruncSerQ7Hom 2 (Stage2.evalV 3 fA3 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = truncSerQToQ7 2 p2_f3Q_Q2 := by
    have hx := toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P2_6.1
    have hy := toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1
    have hz := toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 (toTruncSerQ7Hom 2) fA3 = Stage2.mapV 3 (truncSerQToQ7 2) t3P2_fAQ from funext hfA3_Q2,
      hx, hy, hz, ← Stage2.mapV_evalV]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel
  have hf3Q_M5 : toModSerN 5 (Stage2.evalV 3 fA3 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = p2_f3Q_M5 := by
    have h5 : toModSer5 (Stage2.evalV 3 fA3 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) =
        Stage2.evalV 3 t3P2_fA5 (diskX5 .P2) (diskY5 .P2) (diskZ5 .P2) := by
      rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA3 = t3P2_fA5 from funext hfA3_5, hx5, hy5, hz5]
    rw [toModSerN5_of_toModSer5 h5]; apply modSerN_eq_of_coeff; decide +kernel
  have hxmz_5 : toModSer5 ((diskSpec .P2).xPS - (diskSpec .P2).zPS) = p2_xmz_5 := by
    simp only [map_sub, hx5, hz5]; decide +kernel
  have hL1_5 : toModSer5 ((diskSpec .P2).xPS + (diskSpec .P2).yPS + (diskSpec .P2).zPS) = p2_l1_5 := by
    simp only [map_add, hx5, hy5, hz5]; decide +kernel
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p2_f3Q_Q2 hf3Q_Q2 (by decide) p2_f3Q_M5 hf3Q_M5 (by decide) with
    ⟨h3Q_lt, hq3Q_u, hq3Q_M4, hq3Q_c0, h3Q_ev⟩
  rcases certify_divXPowPS_N (k := 5) (M := 2) (by omega) (by omega) _ p2_g5_Q6 p2_g5_Q6_eq (by decide) p2_g5_M7 p2_g5_M7_eq (by decide) with
    ⟨hg5_lt, hqG5_u, hqG5_M2, hqG5_c0, hg5_ev⟩
  rcases certify_divXPowPS_N (k := 3) (M := 2) (by omega) (by omega) _ p2_f4_Q4 p2_f4_Q4_eq (by decide) p2_f4_M5 p2_f4_M5_eq (by decide) with
    ⟨hf4_lt, hqF4_u, hqF4_M2, hqF4_c0, hf4_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p2_z_Q2 p2_z_Q2_eq (by decide) p2_z_M5 p2_z_M5_eq (by decide) with
    ⟨hz_lt, hqZ_u, hqZ_M4, hqZ_c0, hz_ev⟩
  let q3Q := divXPowPS 1 _ h3Q_lt
  let qG5 := divXPowPS 5 _ hg5_lt
  let qF4 := divXPowPS 3 _ hf4_lt
  let qZ := divXPowPS 1 _ hz_lt
  let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS
  let f2P0PS := Stage2.evalV 3 fA2 1 0 0
  let f3P0PS := Stage2.evalV 3 fA3 1 0 0
  let xmzPS := (diskSpec .P2).xPS - (diskSpec .P2).zPS
  let l1PS := (diskSpec .P2).xPS + (diskSpec .P2).yPS + (diskSpec .P2).zPS
  let pU2 := -(f3P0PS * f2QPS * qG5 * l1PS)
  let qU2 := q3Q * f2P0PS * qF4 * xmzPS * qZ
  have hpU2_M2 : toModSerN 2 pU2 = p2_pU2_2 := by
    dsimp only [pU2, f3P0PS, f2QPS, qG5, l1PS]
    simp only [map_neg, map_mul, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf3P0_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf2Q_5), hqG5_M2,
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hL1_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU2_M2 : toModSerN 2 qU2 = p2_qU2_2 := by
    dsimp only [qU2, q3Q, f2P0PS, qF4, xmzPS, qZ]
    simp only [map_mul, toModSerN_trunc_occ (by decide : 2 ≤ 4) hq3Q_M4,
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf2P0_5), hqF4_M2,
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hxmz_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 4) hqZ_M4]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU2) = p2_pU2_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hpU2_M2
    rw [hc]; decide
  have hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU2) = p2_qU2_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hqU2_M2
    rw [hc]; decide
  let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P2_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
  let mB3 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P2_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
  let g2 : ℤ_[7] → ℤ_[7] := fun mm =>
    -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P2 mm))) +
    log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) -
    h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 .P1) +
    h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 .P4) -
    h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 .P5) +
    2 * h7LocQ7 (ptDiv0Q7 .P2 mm) (baseAltQ7 .P6) +
    ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P2 mm) ⟨tinyDiv [(t3P2_B3 j, mB3 mm j, 0)], degDiv_tinyDiv _⟩ -
    ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P2 mm) ⟨tinyDiv [(t2P2_B3 j, mB2 mm j, 0)], degDiv_tinyDiv _⟩
  let g : ℤ_[7] → ℤ_[7] := fun mm => 3 * g2 mm
  rcases p2_S2_series fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3 pU2 qU2 hpU2_u hqU2_u with ⟨⟨S2, hS2_0⟩⟩
  let S : QcSeries g := (S2.zsmul 3).cast (by funext mm; change (3 : ℤ) • g2 mm = (3 : ℤ_[7]) * g2 mm; simp [zsmul_eq_mul])
  have hc0 : S.c 0 = 0 := by
    have hS0 : S.c 0 = (3 : ℤ_[7]) * S2.c 0 := by change (3 : ℤ) • S2.c 0 = _; simp [zsmul_eq_mul]
    rw [hS0, hS2_0]
    exact p2_c0_zero fA2 fA3 m0_2 m0_3 T2_0 T3_0 hT2_0 hT3_0 hfA20_rat hfA30_rat
      (hdiv20_all T2_0 hT2_0) (hdiv30_all T3_0 hT3_0) q3Q qG5 qF4 qZ hq3Q_c0 hqG5_c0 hqF4_c0 hqZ_c0
  have hmod49 : ∀ mm : ℤ_[7], mod5To49 (PadicInt.toZModPow 5 (g mm)) = 3 * p2H2_49 (mod5To49 (PadicInt.toZModPow 5 mm)) := fun mm =>
    p2_g2_mod49 fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3 hm4_2 hs5_2 hm4_3 hs5_3 pU2 qU2 hpU2_u hqU2_u hpU2_M2 hqU2_M2 mm
  have hg_m : g m = 0 := by
    have hg2_m : g2 m = 0 :=
      p2_H2_zero m hm T2_div T3_div hT2 hT3 h2 fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3
        hf2Q_5 hf2P0_5 hf3P0_5 hxmz_5 (hT2_all m hm T2_div hT2) (hT3_all m hm T3_div hT3)
        q3Q qG5 qF4 qZ hq3Q_u hqG5_u hqF4_u hqZ_u (h3Q_ev m) (hg5_ev m) (hf4_ev m) (hz_ev m)
    change 3 * g2 m = 0; rw [hg2_m, mul_zero]
  have hgdiff : PadicInt.toZModPow 2 (g 1) - PadicInt.toZModPow 2 (g (-1)) = 7 * (2 * (4 : ZMod (7 ^ 2))) := by
    rw [← mod5To49_toZModPow5 (g 1), ← mod5To49_toZModPow5 (g (-1)), hmod49 1, hmod49 (-1)]
    have h1 : mod5To49 (PadicInt.toZModPow 5 (1 : ℤ_[7])) = 1 := by rw [map_one, map_one]
    have hm1 : mod5To49 (PadicInt.toZModPow 5 (-1 : ℤ_[7])) = -1 := by rw [map_neg, map_one, map_neg, map_one]
    rw [h1, hm1]; exact p2_g1_mod49
  let f1 : ℤ_[7] → ℤ_[7] := fun mm => if mm = m then 0 else 1
  exact occupied_elim_direct_mod49 f1 g g S hc0 (fun _ _ h => h.2) p2H1_49 (fun y => 3 * p2H2_49 y)
    (fun mm _ h0 => by
      have heq : mm = m := by by_contra hne; simp [f1, hne] at h0
      subst heq; exact hH1_49)
    (fun mm _ h0 => by rw [← hmod49 mm, h0, map_zero, map_zero])
    p2_uniq_mod49 4 (by decide) hgdiff m hm ⟨by simp [f1], hg_m⟩

end BdmtvSplitCartan13.Stage4

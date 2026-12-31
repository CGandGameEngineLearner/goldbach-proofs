import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP23Mov

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied Residue Disk `P3`
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ### Secant-Line `tanRes` `secP3` (`P3`, `A=P1`, `S1=P4`, `S2=P5`) -/
private def secP3_Lsec5 : Stage2.V 1 ModSer5 := Stage2.linFormV1 ⟨1, 8404, 8404, 13655, 7353⟩ ⟨0, 0, 0, 0, 0⟩ ⟨16806, 0, 0, 0, 0⟩
private def secP3_lsecP0_5 : ModSer5 := ⟨1, 8404, 8404, 13655, 7353⟩
private def secP3_ltanA_5 : ModSer5 := ⟨16806, 8401, 12606, 9456, 8404⟩
private def secP3_s5_1 : ModSer5 := ⟨0, 4202, 16282, 2757, 13746⟩
private def secP3_s5_2 : ModSer5 := ⟨0, 12603, 13129, 11950, 4112⟩
private lemma secP3_hLsec5 (e : Stage2.ReducedMon 1) :
    toModSer5 (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0)
      (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS e) = secP3_Lsec5 e := by
  rcases toModSer5_coords .P3 with ⟨hx, hy, hz⟩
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
  unfold secLineV1 secP3_Lsec5
  rw [show toModSer5 (Stage2.linFormV1 _ _ _ e) = Stage2.linFormV1 (toModSer5 _) (toModSer5 _) (toModSer5 _) e from congrFun (mapV_linFormV1 toModSer5 _ _ _) e]
  simp only [map_sub, map_mul, hA.1, hA.2.1, hA.2.2, hx, hy, hz]; revert e; decide +kernel
private lemma secP3_hlsecP0 :
    toModSer5 ((PowerSeries.C (diskSpec .P1).y0) * (diskSpec .P3).zPS - (PowerSeries.C (diskSpec .P1).z0) * (diskSpec .P3).yPS) = secP3_lsecP0_5 := by
  rcases toModSer5_coords .P3 with ⟨_, hy, hz⟩
  have hyA : toModSer5 (PowerSeries.C (diskSpec .P1).y0) = ModSer5.ofConst (diskY5 .P1).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P1).2.1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P1).coeff0_coords.2.1] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  have hzA : toModSer5 (PowerSeries.C (diskSpec .P1).z0) = ModSer5.ofConst (diskZ5 .P1).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P1).2.2
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P1).coeff0_coords.2.2] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  simp only [map_sub, map_mul, hyA, hzA, hy, hz]; decide +kernel
private lemma secP3_hltanA :
    toModSer5 ((PowerSeries.C (diskSpec .P1).x0) * qfDx (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS +
      (PowerSeries.C (diskSpec .P1).y0) * qfDy (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS +
      (PowerSeries.C (diskSpec .P1).z0) * qfDz (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) = secP3_ltanA_5 := by
  rcases toModSer5_coords .P3 with ⟨hx, hy, hz⟩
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
private theorem secP3_cert :
    let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
    ∃ (m0_1 m0_2 : ℤ_[7])
      (h0_1 : evalPS (7 * m0_1) (dvd_mul_right 7 m0_1) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P4) = 0)
      (h1_1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_1 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P4))) ≠ 0)
      (h0_2 : evalPS (7 * m0_2) (dvd_mul_right 7 m0_2) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P5) = 0)
      (h1_2 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_2 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P5))) ≠ 0),
      PadicInt.toZModPow 4 m0_1 = (0 : ZMod (7 ^ 4)) ∧
      PadicInt.toZModPow 4 m0_2 = (0 : ZMod (7 ^ 4)) ∧
      toModSer5 (henselRootPSFrom 1 LsecPS .P4 m0_1 h0_1 h1_1) = secP3_s5_1 ∧
      toModSer5 (henselRootPSFrom 1 LsecPS .P5 m0_2 h0_2 h1_2) = secP3_s5_2 ∧
      ∀ (m : ℤ_[7]),
        (qcHessPrim (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2 : ℚ_[7]) ≠ 0 →
        (qfDx (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2 : ℚ_[7]) ≠ 0 →
        let m1 := m0_1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P4 m0_1 h0_1 h1_1)
        let m2 := m0_2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P5 m0_2 h0_2 h1_2)
        let p := diskParam .P3 m
        let lsecP0m := (diskSpec .P1).y0 * p.2.2 - (diskSpec .P1).z0 * p.2.1
        let ltanAm := (diskSpec .P1).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P1).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P1).z0 * qfDz p.1 p.2.1 p.2.2
        PadicInt.toZMod lsecP0m ≠ 0 ∧ PadicInt.toZMod ltanAm ≠ 0 ∧
        PadicInt.toZModPow 5 lsecP0m = evalModSer5AtSevenMul secP3_lsecP0_5 (PadicInt.toZModPow 5 m) ∧
        PadicInt.toZModPow 5 ltanAm = evalModSer5AtSevenMul secP3_ltanA_5 (PadicInt.toZModPow 5 m) ∧
        mod5To4 (PadicInt.toZModPow 5 m1) = mod5To4 (henselM5 0 secP3_s5_1 (PadicInt.toZModPow 5 m)) ∧
        mod5To4 (PadicInt.toZModPow 5 m2) = mod5To4 (henselM5 0 secP3_s5_2 (PadicInt.toZModPow 5 m)) ∧
        Disjoint (ptDiv0Q7 .P3 m).1.support (subD0Q7 2 (tanResDivQ7 .P3 m) (degDiv_tanResDivQ7 .P3 m)).1.support ∧
        h7LocQ7 (ptDiv0Q7 .P3 m) (subD0Q7 2 (tanResDivQ7 .P3 m) (degDiv_tanResDivQ7 .P3 m)) =
          log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) / (ltanAm : ℚ_[7]) ^ 2) /
                (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (lsecP0m : ℚ_[7]) ^ 2)) +
          2 * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .P1) +
          2 * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .P4) + 2 * h7LocQ7 (ptDiv0Q7 .P3 m) ⟨tinyDiv [(.P4, m1, 0)], degDiv_tinyDiv _⟩ +
          2 * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .P5) + 2 * h7LocQ7 (ptDiv0Q7 .P3 m) ⟨tinyDiv [(.P5, m2, 0)], degDiv_tinyDiv _⟩ +
          h7LocQ7 (ptDiv0Q7 .P3 m) baseOffsetQ7 :=
  secant_tanRes_cert .P3 .P1 .P4 .P5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    secP3_Lsec5 secP3_hLsec5 secP3_lsecP0_5 secP3_ltanA_5 secP3_hlsecP0 secP3_hltanA
    (by decide) (by decide) (by dsimp only [diskSpec]; decide +kernel)
    0 0 secP3_s5_1 secP3_s5_2 rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def zrB_P3_F : Stage2.V 3 ℤ := mkV3 (-1) 3 (-1) (-2) 0 3 0 0 (-3) 1
private def zrB_P3_pw0 : Fin 3 → ℚ := ![((-4 : ℚ) / 17), ((24 : ℚ) / 17), ((-42 : ℚ) / 17)]
private def zrB_P3_qv0 : Fin 3 → ℚ := ![((6 : ℚ) / 17), ((-18 : ℚ) / 17), ((3 : ℚ) / 17)]
private def zrB_P3_vA0 : Fin 3 → ℚ := ![6, ((-37 : ℚ) / 2), ((17 : ℚ) / 2)]
private lemma zrB_P3_divHom (E0 : Stage2.Div ℚ_[7])
    (hE0 : IsChowWDiv 3 E0 (t2DenW (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2))
    (hFQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrB_P3_F) ≠ 0) :
    Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrB_P3_F)) hFQ =
      E0 + ([(.P1, 2), (.P2, 3), (.P4, 3), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum := by
  rcases toTruncSerQ7_t2PwQv_mul .P3 0 (TruncSerQ.trunc (by decide : 1 ≤ 3) 1) (TruncSerQ.trunc (by decide : 1 ≤ 3) (TruncSerQ.lin 3 0)) (TruncSerQ.trunc (by decide : 1 ≤ 3) wQ3_P3) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.2.2⟩ (![⟨![((-4 : ℚ) / 17)]⟩, ⟨![((24 : ℚ) / 17)]⟩, ⟨![((-42 : ℚ) / 17)]⟩]) (![⟨![((6 : ℚ) / 17)]⟩, ⟨![((-18 : ℚ) / 17)]⟩, ⟨![((3 : ℚ) / 17)]⟩]) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel) with ⟨hPw1, hQv1⟩
  have hspec := t2_chow_poly_spec .P3 0 0
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT2ChowW (-t) 1 c (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := hspec; ⟨P, hP⟩
  have hcp :
      ∃ chowP : Polynomial (Polynomial ℚ_[7]),
        (∀ t c : ℚ_[7], qcT2ChowW (-t) 1 c (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2 = (chowP.eval (Polynomial.C c)).eval t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ 3) * (qcT2ChowW (-t) 1 (0 : ℚ_[7]) (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2 / t2DenW (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2) = evalMonic (fun i => (zrB_P3_pw0 i : ℚ_[7])) t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (3 - 1)) * ((Polynomial.derivative chowP).eval (Polynomial.C (0 : ℚ_[7]))).eval t / t2DenW (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2 = evalQuot (fun i => (zrB_P3_qv0 i : ℚ_[7])) t) := by
    rcases hspec with ⟨P, h1, h2, h3⟩
    have hevP : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t2PwPS .P3 0 i) : ℚ_[7]) = (zrB_P3_pw0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by decide⟩) (hPw1 i)).trans (by change ((((![⟨![((-4 : ℚ) / 17)]⟩, ⟨![((24 : ℚ) / 17)]⟩, ⟨![((-42 : ℚ) / 17)]⟩] : Fin 3 → TruncSerQ 1) i).coeff ⟨0, by decide⟩ : ℚ) : ℚ_[7]) = _; congr 1; clear * - i; revert i; decide +kernel)
    have hevQ : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t2QvPS .P3 0 i) : ℚ_[7]) = (zrB_P3_qv0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by decide⟩) (hQv1 i)).trans (by change ((((![⟨![((6 : ℚ) / 17)]⟩, ⟨![((-18 : ℚ) / 17)]⟩, ⟨![((3 : ℚ) / 17)]⟩] : Fin 3 → TruncSerQ 1) i).coeff ⟨0, by decide⟩ : ℚ) : ℚ_[7]) = _; congr 1; clear * - i; revert i; decide +kernel)
    exact ⟨P, h1, fun t => (h2 t).trans (by congr 1; funext i; exact hevP i), fun t => (h3 t).trans (by congr 1; funext i; exact hevQ i)⟩
  refine divHom_zeroRes_v3_eq (by omega) 0 E0 _ _ hE0 zrB_P3_pw0 zrB_P3_qv0 zrB_P3_vA0 hcp
    (by decide +kernel) (by funext i; fin_cases i <;> decide +kernel) zrB_P3_F hFQ
    (by dsimp only; funext i; fin_cases i <;> decide +kernel) [(.P1, 2), (.P2, 3), (.P4, 3), (.P5, 1)] (by decide) (by decide) (by decide) ?_
  intro bk hbk
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P1 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P3 .P1 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P1 2 (by omega) (TruncSerQ.trunc (by decide : 2 ≤ 6) wQ6_P1) (TruncSerQ.trunc (by decide : 2 ≤ 6) 1) (TruncSerQ.trunc (by decide : 2 ≤ 6) (TruncSerQ.lin 6 0)) ⟨toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P1_6.1, toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P1_6.2.1, toTruncSerQ7_trunc (by decide : 2 ≤ 6) _ _ toTruncSerQ7_P1_6.2.2⟩ zrB_P3_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P1 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P2 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P3 .P2 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P2 3 (by omega) (TruncSerQ.trunc (by decide : 3 ≤ 6) 1) (TruncSerQ.trunc (by decide : 3 ≤ 6) (TruncSerQ.lin 6 1)) (TruncSerQ.trunc (by decide : 3 ≤ 6) wQ6_P2) ⟨toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.1, toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1, toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2⟩ zrB_P3_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P2 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P4 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P3 .P4 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P4 3 (by omega) (TruncSerQ.trunc (by decide : 3 ≤ 5) 1) (TruncSerQ.trunc (by decide : 3 ≤ 5) (TruncSerQ.lin 5 1)) (TruncSerQ.trunc (by decide : 3 ≤ 5) wQ5_P4) ⟨toTruncSerQ7_trunc (by decide : 3 ≤ 5) _ _ toTruncSerQ7_P4_5.1, toTruncSerQ7_trunc (by decide : 3 ≤ 5) _ _ toTruncSerQ7_P4_5.2.1, toTruncSerQ7_trunc (by decide : 3 ≤ 5) _ _ toTruncSerQ7_P4_5.2.2⟩ zrB_P3_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P4 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_singleton.mp hbk with rfl
  have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P5 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P3 .P5 0 0 0 (by decide +kernel)))
  have hord := pt_le_divHom_truncN_d .P5 1 (by omega) (TruncSerQ.trunc (by decide : 1 ≤ 3) 1) (TruncSerQ.trunc (by decide : 1 ≤ 3) (TruncSerQ.lin 3 (-1))) (TruncSerQ.trunc (by decide : 1 ≤ 3) wQ3_P5) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P5_3.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P5_3.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P5_3.2.2⟩ zrB_P3_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P5 0))
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
  dsimp only; rw [hE0_0, zero_add]; exact hord
private def zrA_P3_F : Stage2.V 3 ℤ := mkV3 0 0 (-1) 0 3 1 0 (-4) 1 0
private def zrA_P3_pw0 : Fin 4 → ℚ := ![((9 : ℚ) / 1370), ((-69 : ℚ) / 685), ((369 : ℚ) / 685), ((-1671 : ℚ) / 1370)]
private def zrA_P3_qv0 : Fin 4 → ℚ := ![((-33 : ℚ) / 1370), ((351 : ℚ) / 1370), ((-594 : ℚ) / 685), ((647 : ℚ) / 685)]
private def zrA_P3_vA0 : Fin 4 → ℚ := ![((-1346 : ℚ) / 53), ((17371 : ℚ) / 53), ((-67079 : ℚ) / 53), ((80830 : ℚ) / 53)]
private lemma zrA_P3_divHom (E0 : Stage2.Div ℚ_[7])
    (hE0 : IsChowWDiv 4 E0 (qcT3DenW (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2))
    (hFQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P3_F) ≠ 0) :
    Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P3_F)) hFQ =
      E0 + ([(.P0, 2), (.P1, 1), (.P2, 1), (.P3, 1), (.P4, 3)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum := by
  rcases toTruncSerQ7_t3PwQv_mul .P3 0 (TruncSerQ.trunc (by decide : 1 ≤ 3) 1) (TruncSerQ.trunc (by decide : 1 ≤ 3) (TruncSerQ.lin 3 0)) (TruncSerQ.trunc (by decide : 1 ≤ 3) wQ3_P3) (![⟨![1]⟩, ⟨![((647 : ℚ) / 685)]⟩, ⟨![((267 : ℚ) / 685)]⟩, ⟨![((53 : ℚ) / 685)]⟩, ⟨![((4 : ℚ) / 685)]⟩, ⟨![((1671 : ℚ) / 1370)]⟩, ⟨![((594 : ℚ) / 685)]⟩, ⟨![((63 : ℚ) / 274)]⟩, ⟨![((3 : ℚ) / 137)]⟩, ⟨![((369 : ℚ) / 685)]⟩, ⟨![((351 : ℚ) / 1370)]⟩, ⟨![((9 : ℚ) / 274)]⟩, ⟨![((69 : ℚ) / 685)]⟩, ⟨![((33 : ℚ) / 1370)]⟩, ⟨![((9 : ℚ) / 1370)]⟩]) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.2.2⟩ (by intro k; fin_cases k <;> (dsimp only [qcEvalDeg5]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (![⟨![((9 : ℚ) / 1370)]⟩, ⟨![((-69 : ℚ) / 685)]⟩, ⟨![((369 : ℚ) / 685)]⟩, ⟨![((-1671 : ℚ) / 1370)]⟩]) (![⟨![((-33 : ℚ) / 1370)]⟩, ⟨![((351 : ℚ) / 1370)]⟩, ⟨![((-594 : ℚ) / 685)]⟩, ⟨![((647 : ℚ) / 685)]⟩]) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; apply truncSerQ_eq_of_coeff; decide +kernel) with ⟨hPw1, hQv1⟩
  have hspec := t3_chow_poly_spec .P3 0 0
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := hspec; ⟨P, hP⟩
  have hcp :
      ∃ chowP : Polynomial (Polynomial ℚ_[7]),
        (∀ t c : ℚ_[7], qcT3ChowW (-t) 1 c (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2 = (chowP.eval (Polynomial.C c)).eval t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ 4) * (qcT3ChowW (-t) 1 (0 : ℚ_[7]) (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2 / qcT3DenW (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2) = evalMonic (fun i => (zrA_P3_pw0 i : ℚ_[7])) t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (4 - 1)) * ((Polynomial.derivative chowP).eval (Polynomial.C (0 : ℚ_[7]))).eval t / qcT3DenW (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2 = evalQuot (fun i => (zrA_P3_qv0 i : ℚ_[7])) t) := by
    rcases hspec with ⟨P, h1, h2, h3⟩
    have hevP : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t3PwPS .P3 0 i) : ℚ_[7]) = (zrA_P3_pw0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by decide⟩) (hPw1 i)).trans (by change ((((![⟨![((9 : ℚ) / 1370)]⟩, ⟨![((-69 : ℚ) / 685)]⟩, ⟨![((369 : ℚ) / 685)]⟩, ⟨![((-1671 : ℚ) / 1370)]⟩] : Fin 4 → TruncSerQ 1) i).coeff ⟨0, by decide⟩ : ℚ) : ℚ_[7]) = _; congr 1; clear * - i; revert i; decide +kernel)
    have hevQ : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t3QvPS .P3 0 i) : ℚ_[7]) = (zrA_P3_qv0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by decide⟩) (hQv1 i)).trans (by change ((((![⟨![((-33 : ℚ) / 1370)]⟩, ⟨![((351 : ℚ) / 1370)]⟩, ⟨![((-594 : ℚ) / 685)]⟩, ⟨![((647 : ℚ) / 685)]⟩] : Fin 4 → TruncSerQ 1) i).coeff ⟨0, by decide⟩ : ℚ) : ℚ_[7]) = _; congr 1; clear * - i; revert i; decide +kernel)
    exact ⟨P, h1, fun t => (h2 t).trans (by congr 1; funext i; exact hevP i), fun t => (h3 t).trans (by congr 1; funext i; exact hevQ i)⟩
  refine divHom_zeroRes_v3_eq (by omega) 0 E0 _ _ hE0 zrA_P3_pw0 zrA_P3_qv0 zrA_P3_vA0 hcp
    (by decide +kernel) (by funext i; fin_cases i <;> decide +kernel) zrA_P3_F hFQ
    (by dsimp only; funext i; fin_cases i <;> decide +kernel) [(.P0, 2), (.P1, 1), (.P2, 1), (.P3, 1), (.P4, 3)] (by decide) (by decide) (by decide) ?_
  intro bk hbk
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P0 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P0 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P3 .P0 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P0 2 (by omega) (TruncSerQ.trunc (by decide : 2 ≤ 9) 1) (TruncSerQ.trunc (by decide : 2 ≤ 9) (TruncSerQ.lin 9 0)) (TruncSerQ.trunc (by decide : 2 ≤ 9) wQ9_P0) ⟨toTruncSerQ7_trunc (by decide : 2 ≤ 9) _ _ toTruncSerQ7_P0_9.1, toTruncSerQ7_trunc (by decide : 2 ≤ 9) _ _ toTruncSerQ7_P0_9.2.1, toTruncSerQ7_trunc (by decide : 2 ≤ 9) _ _ toTruncSerQ7_P0_9.2.2⟩ zrA_P3_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P0 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P1 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (1 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P3 .P1 0 0 1 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P1 1 (by omega) (TruncSerQ.trunc (by decide : 1 ≤ 6) wQ6_P1) (TruncSerQ.trunc (by decide : 1 ≤ 6) 1) (TruncSerQ.trunc (by decide : 1 ≤ 6) (TruncSerQ.lin 6 0)) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.2.2⟩ zrA_P3_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P1 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P2 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P3 .P2 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P2 1 (by omega) (TruncSerQ.trunc (by decide : 1 ≤ 6) 1) (TruncSerQ.trunc (by decide : 1 ≤ 6) (TruncSerQ.lin 6 1)) (TruncSerQ.trunc (by decide : 1 ≤ 6) wQ6_P2) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P2_6.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2⟩ zrA_P3_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P2 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P3 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P3 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P3 .P3 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P3 1 (by omega) (TruncSerQ.trunc (by decide : 1 ≤ 3) 1) (TruncSerQ.trunc (by decide : 1 ≤ 3) (TruncSerQ.lin 3 0)) (TruncSerQ.trunc (by decide : 1 ≤ 3) wQ3_P3) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.2.2⟩ zrA_P3_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P3 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_singleton.mp hbk with rfl
  have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P4 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P3 .P4 0 0 0 (by decide +kernel)))
  have hord := pt_le_divHom_truncN_d .P4 3 (by omega) (TruncSerQ.trunc (by decide : 3 ≤ 5) 1) (TruncSerQ.trunc (by decide : 3 ≤ 5) (TruncSerQ.lin 5 1)) (TruncSerQ.trunc (by decide : 3 ≤ 5) wQ5_P4) ⟨toTruncSerQ7_trunc (by decide : 3 ≤ 5) _ _ toTruncSerQ7_P4_5.1, toTruncSerQ7_trunc (by decide : 3 ≤ 5) _ _ toTruncSerQ7_P4_5.2.1, toTruncSerQ7_trunc (by decide : 3 ≤ 5) _ _ toTruncSerQ7_P4_5.2.2⟩ zrA_P3_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P4 0))
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
  dsimp only; rw [hE0_0, zero_add]; exact hord

private lemma p3_uConst_lead
    (h30 : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P3_fA0Q ≠ 0)
    (h20 : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P3_fA0Q ≠ 0)
    (hA : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P3_F) ≠ 0)
    (hB : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P3_F) ≠ 0)
    (hZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 ≠ 0)
    (hY2 : Stage2.mapV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 ≠ 0)
    (hXmZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0) :
    let u :=
      (Stage2.toFuncFieldUnit 3 _ h30) ^ (1 : ℤ) *
      (Stage2.toFuncFieldUnit 3 _ hA) ^ (-1 : ℤ) *
      (Stage2.toFuncFieldUnit 3 _ hB) ^ (1 : ℤ) *
      (Stage2.toFuncFieldUnit 3 _ h20) ^ (-1 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hZ) ^ (7 : ℤ) *
      (Stage2.toFuncFieldUnit 2 _ hY2) ^ (-4 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hXmZ) ^ (1 : ℤ)
    Disjoint (Stage2.divFuncRaw u).support (baseDiv0Q7 .P3).1.support ∧
    h7LocQ7 (baseDiv0Q7 .P3) (Stage2.divFunc u) = log7 ((-340 : ℚ_[7]) / 3607) := by
  intro u
  have hzP3 : ∀ j : Fin 3, j.1 < 0 → wQ3_P3.coeff j = 0 := by decide
  have hzP3r : wQ3_P3.coeff ⟨0, by decide⟩ = (1 : ℚ) := by decide
  have h30_P3 := hasLeadAt_of_truncQ .P3 1 (TruncSerQ.lin 3 0) wQ3_P3 toTruncSerQ7_P3_3 0 (by decide) 1 (by norm_num) hzP3 hzP3r t3P3_fA0Q h30 0 (by decide) (57375 / 5687) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hA_P3 := hasLeadAt_of_truncQ .P3 1 (TruncSerQ.lin 3 0) wQ3_P3 toTruncSerQ7_P3_3 0 (by decide) 1 (by norm_num) hzP3 hzP3r _ hA 1 (by decide) (9 / 2) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hB_P3 := hasLeadAt_of_truncQ .P3 1 (TruncSerQ.lin 3 0) wQ3_P3 toTruncSerQ7_P3_3 0 (by decide) 1 (by norm_num) hzP3 hzP3r _ hB 0 (by decide) 2 (by norm_num) (by decide +kernel) (by decide +kernel)
  have h20_P3 := hasLeadAt_of_truncQ .P3 1 (TruncSerQ.lin 3 0) wQ3_P3 toTruncSerQ7_P3_3 0 (by decide) 1 (by norm_num) hzP3 hzP3r t2P3_fA0Q h20 0 (by decide) (-9 / 5) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hZ_P3 := hasLeadAt_of_truncQ .P3 1 (TruncSerQ.lin 3 0) wQ3_P3 toTruncSerQ7_P3_3 0 (by decide) 1 (by norm_num) hzP3 hzP3r certLineZ_V1 hZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hY2_P3 := hasLeadAt_of_truncQ .P3 1 (TruncSerQ.lin 3 0) wQ3_P3 toTruncSerQ7_P3_3 0 (by decide) 1 (by norm_num) hzP3 hzP3r certConicY2mXZ_V2 hY2 0 (by decide) (-1) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmZ_P3 := hasLeadAt_of_truncQ .P3 1 (TruncSerQ.lin 3 0) wQ3_P3 toTruncSerQ7_P3_3 0 (by decide) 1 (by norm_num) hzP3 hzP3r certLineXmZ_V1 hXmZ 1 (by decide) (-1 / 2) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hzP0 : ∀ j : Fin 4, j.1 < 2 → wQ4_P0.coeff j = 0 := by decide
  have hzP0r : wQ4_P0.coeff ⟨2, by decide⟩ = (1 : ℚ) := by decide
  have h30_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r t3P3_fA0Q h30 0 (by decide) (-90175 / 11374) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hA_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r _ hA 2 (by decide) (-1) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hB_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r _ hB 0 (by decide) (-1) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h20_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r t2P3_fA0Q h20 0 (by decide) (3 / 5) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineZ_V1 hZ 2 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hY2_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certConicY2mXZ_V2 hY2 3 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineXmZ_V1 hXmZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have huP3 : HasLeadAt .P3 u 0 ((21250 : ℚ_[7]) / 17061) := by
    convert ((((((h30_P3.zpow 1).mul (hA_P3.zpow (-1))).mul (hB_P3.zpow 1)).mul (h20_P3.zpow (-1))).mul (hZ_P3.zpow 7)).mul (hY2_P3.zpow (-4))).mul (hXmZ_P3.zpow 1) using 1
    · norm_num
    · simp only [zpow_neg, zpow_neg_one, zpow_one, zpow_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one]; norm_num
  have huP0 : HasLeadAt .P0 u 0 ((-450875 : ℚ_[7]) / 34122) := by
    convert ((((((h30_P0.zpow 1).mul (hA_P0.zpow (-1))).mul (hB_P0.zpow 1)).mul (h20_P0.zpow (-1))).mul (hZ_P0.zpow 7)).mul (hY2_P0.zpow (-4))).mul (hXmZ_P0.zpow 1) using 1
    · norm_num
    · simp only [zpow_neg, zpow_neg_one, zpow_one, zpow_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one]; norm_num
  rcases h7LocQ7_baseDiv0_divFunc_of_hasLeadAt .P3 u ((21250 : ℚ_[7]) / 17061) ((-450875 : ℚ_[7]) / 34122) huP3 huP0 with ⟨hd, hl⟩
  refine ⟨hd, ?_⟩
  rw [hl]; congr 1; norm_num

private def p3_xmz_Q2 : TruncSerQ 2 := ⟨![0, ((-1 : ℚ) / 2)]⟩
private def p3_xmz_M5 : ModSerN 5 := ⟨![0, 8403, 8403, 3152, 9454]⟩
private def p3_xmyz_Q2 : TruncSerQ 2 := ⟨![0, ((-3 : ℚ) / 2)]⟩
private def p3_xmyz_M5 : ModSerN 5 := ⟨![0, 8402, 8403, 3152, 9454]⟩
private def p3_f2Q_5 : ModSer5 := ⟨6721, 9988, 2118, 3122, 4654⟩
private def p3_f2P0_5 : ModSer5 := ⟨3362, 590, 3194, 5720, 9847⟩
private def p3_f3Q_5 : ModSer5 := ⟨5111, 6213, 13717, 16337, 1859⟩
private def p3_f3P0_5 : ModSer5 := ⟨14918, 4402, 6814, 9196, 11704⟩
private def p3_g5_5 : ModSer5 := ⟨3, 10, 8416, 4198, 9435⟩
private def p3_f4_5 : ModSer5 := ⟨16805, 16804, 4202, 12610, 11554⟩
private def p3_z_5 : ModSer5 := ⟨1, 8404, 8404, 13655, 7353⟩
private def p3_l1_5 : ModSer5 := ⟨2, 8405, 8404, 13655, 7353⟩
private def p3_l0_5 : ModSer5 := ⟨3, 8406, 8405, 7351, 5252⟩
private def p3_pU1_2 : ModSerN 2 := ⟨![14669, 5423]⟩
private def p3_qU1_2 : ModSerN 2 := ⟨![10172, 8106]⟩
private def p3_pU2_2 : ModSerN 2 := ⟨![3536, 4568]⟩
private def p3_qU2_2 : ModSerN 2 := ⟨![6428, 6519]⟩

private lemma p3_xmz_Q2_eq : toTruncSerQ7Hom 2 ((diskSpec .P3).xPS - (diskSpec .P3).zPS) = truncSerQToQ7 2 p3_xmz_Q2 := by
  have hx := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P3_3.1
  have hz := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P3_3.2.2
  rw [map_sub, hx, hz, ← map_sub]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p3_xmz_M5_eq : toModSerN 5 ((diskSpec .P3).xPS - (diskSpec .P3).zPS) = p3_xmz_M5 := by
  rcases toModSer5_coords .P3 with ⟨hx, _, hz⟩
  rw [toModSerN5_of_toModSer5 (show toModSer5 ((diskSpec .P3).xPS - (diskSpec .P3).zPS) = diskX5 .P3 - diskZ5 .P3 by simp only [map_sub, hx, hz])]
  apply modSerN_eq_of_coeff; decide +kernel

private lemma p3_xmyz_Q2_eq : toTruncSerQ7Hom 2 ((diskSpec .P3).xPS - (diskSpec .P3).yPS - (diskSpec .P3).zPS) = truncSerQToQ7 2 p3_xmyz_Q2 := by
  have hx := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P3_3.1
  have hy := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P3_3.2.1
  have hz := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P3_3.2.2
  rw [map_sub, map_sub, hx, hy, hz, ← map_sub, ← map_sub]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p3_xmyz_M5_eq : toModSerN 5 ((diskSpec .P3).xPS - (diskSpec .P3).yPS - (diskSpec .P3).zPS) = p3_xmyz_M5 := by
  rcases toModSer5_coords .P3 with ⟨hx, hy, hz⟩
  rw [toModSerN5_of_toModSer5 (show toModSer5 ((diskSpec .P3).xPS - (diskSpec .P3).yPS - (diskSpec .P3).zPS) = diskX5 .P3 - diskY5 .P3 - diskZ5 .P3 by simp only [map_sub, hx, hy, hz])]
  apply modSerN_eq_of_coeff; decide +kernel


private def p3Base49 (B : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (h7BaseDiv0BaseAlt5 B .P3) + h7TinyBaseAlt49 B .P3 y

private def p3Tiny49 (B : Disk11) (m49 : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  h7TinyBaseAlt49 .P3 B m49 - h7TinyBaseAlt49 .P0 B m49

private def p3Off49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (h7BaseDiv0BaseOffset5 .P3) + h7TinyBaseOffset49 .P3 y

private def p3W49 (k : Fin 3) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (baseHeightW5 .P3 k) + h7TinyW49 k .P3 y

private def p3H1_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  -globalQ1Disk49 .P3 y +
  log7Mod49 ((mod5To49 (p3_pU1_2.coeff 0) + 7 * mod5To49 (p3_pU1_2.coeff 1) * y) *
    (mod5To49 (p3_qU1_2.coeff 0) + 7 * mod5To49 (p3_qU1_2.coeff 1) * y)⁻¹) +
  4 * p3Off49 y - 3 * p3W49 2 y - p3Base49 .P1 y - p3Base49 .P4 y + 5 * p3Base49 .P5 y +
  3 * p3Base49 .V0 y + 3 * p3Base49 .V3 y +
  3 * (p3Tiny49 .P5 (henselM49 (t2P3_m4 0) (t2P3_s5 0) y) +
       p3Tiny49 .V0 (henselM49 (t2P3_m4 1) (t2P3_s5 1) y) +
       p3Tiny49 .V3 (henselM49 (t2P3_m4 2) (t2P3_s5 2) y)) +
  2 * (p3Tiny49 .P4 (henselM49 0 secP3_s5_1 y) +
       p3Tiny49 .P5 (henselM49 0 secP3_s5_2 y))

private def p3H2_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  -globalQ2Disk49 .P3 y +
  log7Mod49 ((mod5To49 (p3_pU2_2.coeff 0) + 7 * mod5To49 (p3_pU2_2.coeff 1) * y) *
    (mod5To49 (p3_qU2_2.coeff 0) + 7 * mod5To49 (p3_qU2_2.coeff 1) * y)⁻¹) +
  2 * p3Off49 y + p3W49 2 y + 3 * p3Base49 .P1 y - 2 * p3Base49 .P2 y + 2 * p3Base49 .P4 y +
  2 * p3Base49 .P5 y + p3Base49 .V1 y +
  (p3Tiny49 .V0 (henselM49 (t3P3_m4 0) (t3P3_s5 0) y) +
   p3Tiny49 .V1 (henselM49 (t3P3_m4 1) (t3P3_s5 1) y) +
   p3Tiny49 .V3 (henselM49 (t3P3_m4 2) (t3P3_s5 2) y)) -
  (p3Tiny49 .P5 (henselM49 (t2P3_m4 0) (t2P3_s5 0) y) +
   p3Tiny49 .V0 (henselM49 (t2P3_m4 1) (t2P3_s5 1) y) +
   p3Tiny49 .V3 (henselM49 (t2P3_m4 2) (t2P3_s5 2) y))

private lemma p3_uniq_mod49 (y : ZMod (7 ^ 2)) (h : p3H1_49 y = 0 ∧ p3H2_49 y = 0) : mod49To7 y = 0 := by
  revert y h; decide +kernel

private lemma p3_g1_mod49 : p3H2_49 1 - p3H2_49 (-1) = 7 * (2 * (4 : ZMod (7 ^ 2))) := by
  decide +kernel


private lemma p3_H1_zero (m : ℤ_[7]) (hm : m ≠ 0) (T2_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2))
    (hHess : qcHessPrim (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2 ≠ 0)
    (hDx : qfDx (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2 ≠ 0)
    (h1 : qcH1 .P3 m T2_div hT2.deg = 0) :
    p3H1_49 (mod5To49 (PadicInt.toZModPow 5 m)) = 0 := by
  rcases t2P3_cert with ⟨vA2, hM2, m0_2, h0_2, h1_2, hfA2_5, hm4_2, hs5_2, _, _, hT2_all⟩
  rcases secP3_cert with ⟨m0_s1, m0_s2, h0_s1, h1_s1, h0_s2, h1_s2, hm4_s1, hm4_s2, hs5_s1, hs5_s2, hsec_all⟩
  let fA2 := chowMovingF 0 (t2PwPS .P3 0) vA2 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P3_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P3_b s)) hM2
  rcases toModSer5_coords .P3 with ⟨hx5, hy5, hz5⟩
  let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
  let f2P0PS := Stage2.evalV 3 fA2 1 0 0
  let f4PS := qcF4Prim (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
  let l1PS := (diskSpec .P3).xPS + (diskSpec .P3).yPS + (diskSpec .P3).zPS
  let l0PS := lineL0 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
  let lsecPS := PowerSeries.C (diskSpec .P1).y0 * (diskSpec .P3).zPS - PowerSeries.C (diskSpec .P1).z0 * (diskSpec .P3).yPS
  let ltanPS := PowerSeries.C (diskSpec .P1).x0 * qfDx (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS +
    PowerSeries.C (diskSpec .P1).y0 * qfDy (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS +
    PowerSeries.C (diskSpec .P1).z0 * qfDz (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
  have hf2Q_5 : toModSer5 f2QPS = p3_f2Q_5 := by
    dsimp only [f2QPS]; rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P3_fA5 from funext hfA2_5, hx5, hy5, hz5]; decide +kernel
  have hf2P0_5 : toModSer5 f2P0PS = p3_f2P0_5 := by
    dsimp only [f2P0PS]; rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P3_fA5 from funext hfA2_5, map_one, map_zero]; decide +kernel
  have hf4_5 : toModSer5 f4PS = p3_f4_5 := by
    simp only [f4PS, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hx5, hy5, hz5]; decide +kernel
  have hz_5 : toModSer5 (diskSpec .P3).zPS = p3_z_5 := by rw [hz5]; decide +kernel
  have hL1_5 : toModSer5 l1PS = p3_l1_5 := by simp only [l1PS, map_add, hx5, hy5, hz5]; decide +kernel
  have hL0_5 : toModSer5 l0PS = p3_l0_5 := by simp only [l0PS, lineL0, map_add, map_mul, map_ofNat, hy5, hz5]; decide +kernel
  let pU1 := f2P0PS ^ 3 * lsecPS ^ 2 * f4PS ^ 3 * l0PS ^ 13
  let qU1 := f2QPS ^ 3 * ltanPS ^ 2 * (diskSpec .P3).zPS ^ 9 * l1PS ^ 3
  have hpU1_M2 : toModSerN 2 pU1 = p3_pU1_2 := by
    dsimp only [pU1, lsecPS]
    simp only [map_mul, map_pow, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf2P0_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 secP3_hlsecP0),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf4_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hL0_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU1_M2 : toModSerN 2 qU1 = p3_qU1_2 := by
    dsimp only [qU1, ltanPS]
    simp only [map_mul, map_pow, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf2Q_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 secP3_hltanA),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hz_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hL1_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU1_u : PadicInt.toZMod (PowerSeries.constantCoeff pU1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU1) = p3_pU1_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hpU1_M2
    rw [hc]; decide
  have hqU1_u : PadicInt.toZMod (PowerSeries.constantCoeff qU1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU1) = p3_qU1_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hqU1_M2
    rw [hc]; decide
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let p := diskParam .P3 m
  have hne_u : ∀ (q : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0 →
      (ev q : ℚ_[7]) ≠ 0 := fun q hq h0 =>
    hq (by rw [← toZMod_evalPS (dvd_mul_right 7 m) q, PadicInt.coe_eq_zero.mp h0, map_zero])
  have hf2Q_u : PadicInt.toZMod (PowerSeries.constantCoeff f2QPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2QPS).c0 ≠ 0; rw [hf2Q_5]; decide
  have hf2P0_u : PadicInt.toZMod (PowerSeries.constantCoeff f2P0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2P0PS).c0 ≠ 0; rw [hf2P0_5]; decide
  have hf4_u : PadicInt.toZMod (PowerSeries.constantCoeff f4PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f4PS).c0 ≠ 0; rw [hf4_5]; decide
  have hz_u : PadicInt.toZMod (PowerSeries.constantCoeff (diskSpec .P3).zPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 (diskSpec .P3).zPS).c0 ≠ 0; rw [hz_5]; decide
  have hl0_u : PadicInt.toZMod (PowerSeries.constantCoeff l0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 l0PS).c0 ≠ 0; rw [hL0_5]; decide
  have hf2Q_ne := hne_u f2QPS hf2Q_u; have hf2P0_ne := hne_u f2P0PS hf2P0_u
  have hf4_ne := hne_u f4PS hf4_u; have hz_ne := hne_u (diskSpec .P3).zPS hz_u; have hl0_ne := hne_u l0PS hl0_u
  have hl1_ne : ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P3 m
  have hHess_ne : ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr hHess
  have hDx_ne : ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr hDx
  rcases hT2_all m hm T2_div hT2 hf2Q_ne hf2P0_ne with ⟨_, hd_T2, hv_T2⟩
  rcases hsec_all m hHess_ne hDx_ne with ⟨hlsec_u, hltan_u, _, _, _, _, hd_tan, hv_tan⟩
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .P3 .P1 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .P3 .P4 (by decide) (by decide) m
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
      log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) /
        (((diskSpec .P1).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P1).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P1).z0 * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2) /
        (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (((diskSpec .P1).y0 * p.2.2 - (diskSpec .P1).z0 * p.2.1 : ℤ_[7]) : ℚ_[7]) ^ 2)) +
      log7 (qcPsi1Q7 .P3 m) =
      log7 ((ev pU1 : ℚ_[7]) / (ev qU1 : ℚ_[7])) := by
    have hev_lsec : (diskSpec .P1).y0 * p.2.2 - (diskSpec .P1).z0 * p.2.1 = ev lsecPS := by
      simp only [ev, p, lsecPS, map_sub, map_mul, evalPS_C]; rfl
    have hev_ltan : (diskSpec .P1).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P1).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P1).z0 * qfDz p.1 p.2.1 p.2.2 = ev ltanPS := by
      simp only [ev, p, ltanPS, qfDx, qfDy, qfDz, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, evalPS_C]; rfl
    have hlsec_ne : (ev lsecPS : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (fun h0 => hlsec_u (by rw [hev_lsec, h0, map_zero]))
    have hltan_ne : (ev ltanPS : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (fun h0 => hltan_u (by rw [hev_ltan, h0, map_zero]))
    have hL1_ev : ev l1PS = p.1 + p.2.1 + p.2.2 := by simp only [ev, p, l1PS, map_add]; rfl
    have hL1_coe : ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) = (p.1 : ℚ_[7]) + p.2.1 + p.2.2 := by simp
    have hPsi1N : ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev f4PS : ℚ_[7]) ^ 3 * ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * (ev l0PS : ℚ_[7]) ^ 13 := by
      have h : qcPsi1Num p.1 p.2.1 p.2.2 = (ev f4PS) ^ 3 * qfDx p.1 p.2.1 p.2.2 * (ev l0PS) ^ 13 := by
        simp only [ev, p, qcPsi1Num, f4PS, qcF4Prim, lineL0, l0PS, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow]
    have hPsi1D : ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (diskSpec .P3).zPS : ℚ_[7]) ^ 9 * ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 13 := by
      have h : qcPsi1Den p.1 p.2.1 p.2.2 = (ev (diskSpec .P3).zPS) ^ 9 * qcHessPrim p.1 p.2.1 p.2.2 * (p.1 + p.2.1 + p.2.2) ^ 13 := by
        simp only [ev, p, qcPsi1Den, lineL1]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow]; simp
    have hA_ne : ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf2Q_ne (pow_ne_zero 3 hl1_ne)) hf2P0_ne
    have hB_ne : (((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) / (ev ltanPS : ℚ_[7]) ^ 2) /
        (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (ev lsecPS : ℚ_[7]) ^ 2) ≠ 0 :=
      div_ne_zero (div_ne_zero (mul_ne_zero hHess_ne (hL1_coe.symm ▸ hl1_ne)) (pow_ne_zero 2 hltan_ne)) (div_ne_zero hDx_ne (pow_ne_zero 2 hlsec_ne))
    have hD_ne : qcPsi1Q7 .P3 m ≠ 0 := by
      unfold qcPsi1Q7; dsimp only; change ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0
      rw [hPsi1N, hPsi1D]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hf4_ne) hDx_ne) (pow_ne_zero 13 hl0_ne))
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 9 hz_ne) hHess_ne) (pow_ne_zero 13 hl1_ne))
    rw [hev_lsec, hev_ltan]
    have hpow3 : ∀ (x : ℚ_[7]), x ≠ 0 → -3 * log7 x = log7 (x ^ (-3 : ℤ)) := fun x hx => by rw [log7_zpow hx (-3)]; norm_num
    rw [hpow3 _ hA_ne, ← log7_mul (zpow_ne_zero (-3) hA_ne) hB_ne, ← log7_mul (mul_ne_zero (zpow_ne_zero (-3) hA_ne) hB_ne) hD_ne]
    congr 1; unfold qcPsi1Q7; dsimp only
    change ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3 / (ev f2P0PS : ℚ_[7])) ^ (-3 : ℤ) * _ *
      (((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) = _
    rw [hPsi1N, hPsi1D, hL1_coe]
    simp only [pU1, qU1, map_mul, map_pow, hL1_ev, hL1_coe, PadicInt.coe_mul, PadicInt.coe_pow]
    exact (by
      intro vl1 vf2Q vf2P0 vl0 vlsec vltan vf4 vz vHess vDx
        (h2 : vl1 ≠ 0) (h3 : vf2Q ≠ 0) (h4 : vf2P0 ≠ 0) (h5 : vl0 ≠ 0) (h6 : vlsec ≠ 0)
        (h7 : vltan ≠ 0) (h8 : vf4 ≠ 0) (h9 : vz ≠ 0) (h10 : vHess ≠ 0) (h11 : vDx ≠ 0)
      simp only [zpow_neg, zpow_ofNat]; field_simp :
      ∀ (vl1 vf2Q vf2P0 vl0 vlsec vltan vf4 vz vHess vDx : ℚ_[7]),
        vl1 ≠ 0 → vf2Q ≠ 0 → vf2P0 ≠ 0 → vl0 ≠ 0 → vlsec ≠ 0 → vltan ≠ 0 →
        vf4 ≠ 0 → vz ≠ 0 → vHess ≠ 0 → vDx ≠ 0 →
        ((vf2Q / vl1 ^ 3 / vf2P0) ^ (-3 : ℤ)) *
        ((vHess * vl1 / vltan ^ 2) / (vDx / vlsec ^ 2)) *
        ((vf4 ^ 3 * vDx * vl0 ^ 13) / (vz ^ 9 * vHess * vl1 ^ 13)) =
        (vf2P0 ^ 3 * vlsec ^ 2 * vf4 ^ 3 * vl0 ^ 13) / (vf2Q ^ 3 * vltan ^ 2 * vz ^ 9 * vl1 ^ 3))
      _ _ _ _ _ _ _ _ _ _ hl1_ne hf2Q_ne hf2P0_ne hl0_ne hlsec_ne hltan_ne hf4_ne hz_ne hHess_ne hDx_ne
  have h0 := congrArg (fun x => mod5To49 (PadicInt.toZModPow 5 x)) h1'
  rw [map_zero, map_zero] at h0; rw [← h0]
  let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0)
    (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
  let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P3_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
  let mS1 := m0_s1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P4 m0_s1 h0_s1 h1_s1)
  let mS2 := m0_s2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P5 m0_s2 h0_s2 h1_s2)
  have hmT2 : ∀ j : Fin 3, mod5To49 (PadicInt.toZModPow 5 (mB2 j)) =
      henselM49 (t2P3_m4 j) (t2P3_s5 j) (mod5To49 (PadicInt.toZModPow 5 m)) := fun j =>
    mod5To49_hensel_root 3 (t2P3_B3 j) fA2 (m0_2 j) (h0_2 j) (h1_2 j) (t2P3_m4 j) (t2P3_s5 j) (hm4_2 j) (hs5_2 j) m
  have hmS1 : mod5To49 (PadicInt.toZModPow 5 mS1) = henselM49 0 secP3_s5_1 (mod5To49 (PadicInt.toZModPow 5 m)) :=
    mod5To49_hensel_root 1 .P4 LsecPS m0_s1 h0_s1 h1_s1 0 secP3_s5_1 hm4_s1 hs5_s1 m
  have hmS2 : mod5To49 (PadicInt.toZModPow 5 mS2) = henselM49 0 secP3_s5_2 (mod5To49 (PadicInt.toZModPow 5 m)) :=
    mod5To49_hensel_root 1 .P5 LsecPS m0_s2 h0_s2 h1_s2 0 secP3_s5_2 hm4_s2 hs5_s2 m
  have hcomb_eq : mod5To49 (PadicInt.toZModPow 5 (
      -trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P3 m))) +
      log7 ((ev pU1 : ℚ_[7]) / (ev qU1 : ℚ_[7])) +
      4 * h7LocQ7 (ptDiv0Q7 .P3 m) baseOffsetQ7 - 3 * h7LocQ7 (ptDiv0Q7 .P3 m) (WBasisQ7 2) -
      h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .P1) - h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .P4) +
      5 * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .P5) +
      3 * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .V0) + 3 * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .V3) +
      3 * ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P3 m) ⟨tinyDiv [(t2P3_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩ +
      2 * (h7LocQ7 (ptDiv0Q7 .P3 m) ⟨tinyDiv [(.P4, mS1, 0)], degDiv_tinyDiv _⟩ +
           h7LocQ7 (ptDiv0Q7 .P3 m) ⟨tinyDiv [(.P5, mS2, 0)], degDiv_tinyDiv _⟩))) =
      p3H1_49 (mod5To49 (PadicInt.toZModPow 5 m)) := by
    dsimp only [ev]
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, Fin.sum_univ_three,
      toZModPow5_trueGlobalQ1_disk, mod5To49_globalQ1Disk5,
      mod5To49_log7_unit_div_N2 hpU1_u hqU1_u hpU1_M2 hqU1_M2,
      toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To49_h7TinyBaseOffset5,
      toZModPow5_h7LocQ7_ptDiv0_WBasis, mod5To49_h7TinyW5,
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P3 .P1 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P3 .P4 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P3 .P5 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P3 .V0 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P3 .V3 (by decide) (by decide),
      mod5To49_h7TinyBaseAlt5]
    rw [mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P3 (t2P3_B3 0) (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P3 (t2P3_B3 1) (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P3 (t2P3_B3 2) (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P3 .P4 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P3 .P5 (by decide) (by decide),
      hmT2 0, hmT2 1, hmT2 2, hmS1, hmS2]
    rw [show t2P3_B3 0 = .P5 from rfl, show t2P3_B3 1 = .V0 from rfl, show t2P3_B3 2 = .V3 from rfl]
    unfold p3H1_49 p3Base49 p3Tiny49 p3Off49 p3W49; ring
  rw [← hcomb_eq]; congr 2
  dsimp only [ev, p, f2QPS, f2P0PS, fA2, LsecPS] at hlog_comb ⊢
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    rlineWDiv_three, show rlineWDiv 0 = 0 from rfl, h7LocQ7_zero_right, add_zero, zero_add, Fin.sum_univ_three,
    Nat.cast_add, Nat.cast_one]
  rw [show baseAltQ7 (t2P3_B3 0) = baseAltQ7 .P5 from rfl, show baseAltQ7 (t2P3_B3 1) = baseAltQ7 .V0 from rfl,
    show baseAltQ7 (t2P3_B3 2) = baseAltQ7 .V3 from rfl]
  linear_combination -hlog_comb


private lemma p3_c0_zero
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (T2_0 T3_0 : Stage2.Div ℚ_[7])
    (hT2_0 : IsChowWDiv 3 T2_0 (t2DenW (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2))
    (hT3_0 : IsChowWDiv 4 T3_0 (qcT3DenW (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2))
    (hfA20_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P3_fA0Q)
    (hfA30_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P3_fA0Q)
    (hdiv20_all : let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2);
      ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q = ([0, 3].map (RLineF ℚ_[7])).sum + (([] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum + T2_0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t2P3_B3 j) (m0_2 j))) 1)
    (hdiv30_all : let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3);
      ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q = (([] : List (Fin 4)).map (RLineF ℚ_[7])).sum + ([(.P1, 2), (.P5, 3)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum + T3_0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t3P3_B3 j) (m0_3 j))) 1)
    (qXmZ qXmYmZ : PowerSeries ℤ_[7])
    (hqXmZ_c0 : ((PowerSeries.constantCoeff qXmZ : ℤ_[7]) : ℚ_[7]) = (p3_xmz_Q2.coeff ⟨1, by omega⟩ : ℚ_[7]))
    (hqXmYmZ_c0 : ((PowerSeries.constantCoeff qXmYmZ : ℤ_[7]) : ℚ_[7]) = (p3_xmyz_Q2.coeff ⟨1, by omega⟩ : ℚ_[7])) :
    let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
    let f2P0PS := Stage2.evalV 3 fA2 1 0 0
    let f3QPS := Stage2.evalV 3 fA3 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
    let f3P0PS := Stage2.evalV 3 fA3 1 0 0
    let g5PS := qcG5Prim (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
    let f4PS := qcF4Prim (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
    let pU2 := -(f3P0PS * f2QPS * g5PS * qXmYmZ)
    let qU2 := f3QPS * f2P0PS * f4PS * qXmZ * (diskSpec .P3).zPS;
    (-trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P3 0)))) +
    log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) +
    2 * h7LocQ7 (baseDiv0Q7 .P3) baseOffsetQ7 +
    h7LocQ7 (baseDiv0Q7 .P3) (WBasisQ7 2) +
    3 * h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .P1) -
    2 * h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .P2) +
    2 * h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .P4) +
    2 * h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .P5) +
    h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .V1) +
    (∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P3) ⟨tinyDiv [(t3P3_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) -
    (∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P3) ⟨tinyDiv [(t2P3_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) = 0 := by
  intro f2QPS f2P0PS f3QPS f3P0PS g5PS f4PS pU2 qU2
  rcases hdiv20_all with ⟨hf20_ne, hdiv20⟩
  rcases hdiv30_all with ⟨hf30_ne, hdiv30⟩
  have h30_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P3_fA0Q ≠ 0 := hfA30_rat ▸ hf30_ne
  have h20_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P3_fA0Q ≠ 0 := hfA20_rat ▸ hf20_ne
  have hA_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P3_F) ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨(2, 0, 1), by decide⟩; simp [Stage2.mapV, zrA_P3_F, mkV3] at h
  have hB_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P3_F) ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨(3, 0, 0), by decide⟩; simp [Stage2.mapV, zrB_P3_F, mkV3] at h
  have hZ_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 0 0 1
    rw [h0, Stage2.evalV_zero, show Stage2.evalV 1 certLineZ_V1 0 0 1 = 1 by decide +kernel, map_one] at h; exact one_ne_zero h
  have hY2_ne : Stage2.mapV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 0 1 0
    rw [h0, Stage2.evalV_zero, show Stage2.evalV 2 certConicY2mXZ_V2 0 1 0 = 1 by decide +kernel, map_one] at h; exact one_ne_zero h
  have hXmZ_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 1 0 0
    rw [h0, Stage2.evalV_zero, show Stage2.evalV 1 certLineXmZ_V1 1 0 0 = 1 by decide +kernel, map_one] at h; exact one_ne_zero h
  have hAZ_eq : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P3_F) =
      Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P3_F) := by funext e; simp [Stage2.mapV]
  have hBZ_eq : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrB_P3_F) =
      Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P3_F) := by funext e; simp [Stage2.mapV]
  have hdivA := zrA_P3_divHom T3_0 hT3_0 (hAZ_eq.symm ▸ hA_ne)
  have hdivB := zrB_P3_divHom T2_0 hT2_0 (hBZ_eq.symm ▸ hB_ne)
  let u :=
    (Stage2.toFuncFieldUnit 3 _ h30_ne) ^ (1 : ℤ) *
    (Stage2.toFuncFieldUnit 3 _ hA_ne) ^ (-1 : ℤ) *
    (Stage2.toFuncFieldUnit 3 _ hB_ne) ^ (1 : ℤ) *
    (Stage2.toFuncFieldUnit 3 _ h20_ne) ^ (-1 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hZ_ne) ^ (7 : ℤ) *
    (Stage2.toFuncFieldUnit 2 _ hY2_ne) ^ (-4 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hXmZ_ne) ^ (1 : ℤ)
  have hdiv_u : Stage2.divFunc u =
      ((8 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P4) + (9 : ℤ) • (baseAltQ7 .P2 - baseAltQ7 .P4) + (2 : ℤ) • (baseAltQ7 .P2 - baseAltQ7 .P5)) +
      (2 : ℤ) • baseOffsetQ7 + WBasisQ7 2 + (3 : ℤ) • baseAltQ7 .P1 - (2 : ℤ) • baseAltQ7 .P2 +
      (2 : ℤ) • baseAltQ7 .P4 + (2 : ℤ) • baseAltQ7 .P5 + baseAltQ7 .V1 +
      (∑ j : Fin 3, ⟨tinyDiv [(t3P3_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) -
      (∑ j : Fin 3, ⟨tinyDiv [(t2P3_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) := by
    apply Subtype.ext; change Stage2.divFuncRaw u = _
    simp only [u, Stage2.divFuncRaw_mul, divFuncRaw_zpow, divFuncRaw_toFuncFieldUnit_eq]
    have hdiv30' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P3_fA0Q) h30_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3)) hf30_ne := by congr 1; exact hfA30_rat.symm
    have hdiv20' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P3_fA0Q) h20_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2)) hf20_ne := by congr 1; exact hfA20_rat.symm
    have hdivA' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P3_F)) hA_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P3_F)) (hAZ_eq.symm ▸ hA_ne) := by congr 1
    have hdivB' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P3_F)) hB_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrB_P3_F)) (hBZ_eq.symm ▸ hB_ne) := by congr 1
    have hR3_eq : RLineF ℚ_[7] 3 = (3 : ℤ) • D0_altQ7 - baseOffsetQ7.1 - (WBasisQ7 2).1 := by
      simpa [rlineWDiv] using RLineF_eq_rlineWDiv 3
    rw [hdiv30', hdiv30, hdiv20', hdiv20, hdivA', hdivA, hdivB', hdivB,
      divHom_Z_Q7_occ hZ_ne, divHom_Y2mXZ_Q7_occ hY2_ne, divHom_XmZ_Q7_occ hXmZ_ne]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, hR3_eq]
    ext pl
    simp only [Fin.sum_univ_three, AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul,
      baseAltQ7, baseOffsetQ7, tinyDiv, t3P3_B3, t2P3_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, add_zero]
    ring
  have hlead := (p3_uConst_lead h30_ne h20_ne hA_ne hB_ne hZ_ne hY2_ne hXmZ_ne).2
  have hloc_u : h7LocQ7 (baseDiv0Q7 .P3) (Stage2.divFunc u) =
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P3 0))) +
      2 * h7LocQ7 (baseDiv0Q7 .P3) baseOffsetQ7 +
      h7LocQ7 (baseDiv0Q7 .P3) (WBasisQ7 2) +
      3 * h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .P1) -
      2 * h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .P2) +
      2 * h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .P4) +
      2 * h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .P5) +
      h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .V1) +
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P3) ⟨tinyDiv [(t3P3_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P3) ⟨tinyDiv [(t2P3_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
    have hdB : ∀ (B : Disk11), B ≠ .P3 → B ≠ .P0 → Disjoint (baseDiv0Q7 .P3).1.support (baseAltQ7 B).1.support :=
      fun B h3 h0 => disjoint_ptDiv0Q7_baseAltQ7 .P3 B h3.symm h0 0
    have hdT : ∀ (B : Disk11) (x : ℤ_[7]), B ≠ .P3 → B ≠ .P0 → Disjoint (baseDiv0Q7 .P3).1.support (tinyDiv [(B, x, 0)]).support :=
      fun B x h3 h0 => disjoint_ptDiv0Q7_tinyDiv1 .P3 B h3 h0 0 x
    have hdO : Disjoint (baseDiv0Q7 .P3).1.support baseOffsetQ7.1.support := disjoint_ptDiv0Q7_baseOffsetQ7 .P3 0
    have hdW2 : Disjoint (baseDiv0Q7 .P3).1.support (WBasisQ7 2).1.support := disjoint_baseDiv0Q7_WBasisQ7 .P3 2
    have hd_EP3 : Disjoint (baseDiv0Q7 .P3).1.support
        ((8 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P4) + (9 : ℤ) • (baseAltQ7 .P2 - baseAltQ7 .P4) + (2 : ℤ) • (baseAltQ7 .P2 - baseAltQ7 .P5)).1.support :=
      disjoint_support_add (disjoint_support_add
        (Disjoint.mono_right (support_zsmul_subset (8 : ℤ) _) (disjoint_support_sub (hdB .P1 (by decide) (by decide)) (hdB .P4 (by decide) (by decide))))
        (Disjoint.mono_right (support_zsmul_subset (9 : ℤ) _) (disjoint_support_sub (hdB .P2 (by decide) (by decide)) (hdB .P4 (by decide) (by decide)))))
        (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (disjoint_support_sub (hdB .P2 (by decide) (by decide)) (hdB .P5 (by decide) (by decide))))
    have hd_t3 : Disjoint (baseDiv0Q7 .P3).1.support (∑ j : Fin 3, (⟨tinyDiv [(t3P3_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7])).1.support := by
      rw [Fin.sum_univ_three]
      exact disjoint_support_add (disjoint_support_add (hdT (t3P3_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P3_B3 1) (m0_3 1) (by decide) (by decide))) (hdT (t3P3_B3 2) (m0_3 2) (by decide) (by decide))
    have hd_t2 : Disjoint (baseDiv0Q7 .P3).1.support (∑ j : Fin 3, (⟨tinyDiv [(t2P3_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7])).1.support := by
      rw [Fin.sum_univ_three]
      exact disjoint_support_add (disjoint_support_add (hdT (t2P3_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P3_B3 1) (m0_2 1) (by decide) (by decide))) (hdT (t2P3_B3 2) (m0_2 2) (by decide) (by decide))
    rw [hdiv_u]
    have h1 := disjoint_support_add hd_EP3 (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hdO)
    have h2 := disjoint_support_add h1 hdW2
    have h3 := disjoint_support_add h2 (Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) (hdB .P1 (by decide) (by decide)))
    have h4 := disjoint_support_sub h3 (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (hdB .P2 (by decide) (by decide)))
    have h5 := disjoint_support_add h4 (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (hdB .P4 (by decide) (by decide)))
    have h6 := disjoint_support_add h5 (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (hdB .P5 (by decide) (by decide)))
    have h7 := disjoint_support_add h6 (hdB .V1 (by decide) (by decide))
    have h8 := disjoint_support_add h7 hd_t3
    rw [h7LocQ7_sub_right h8 hd_t2, h7LocQ7_add_right h7 hd_t3,
      h7LocQ7_add_right h6 (hdB .V1 (by decide) (by decide)),
      h7LocQ7_add_right h5 (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (hdB .P5 (by decide) (by decide))),
      h7LocQ7_add_right h4 (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (hdB .P4 (by decide) (by decide))),
      h7LocQ7_sub_right h3 (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (hdB .P2 (by decide) (by decide))),
      h7LocQ7_add_right h2 (Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) (hdB .P1 (by decide) (by decide))),
      h7LocQ7_add_right h1 hdW2,
      h7LocQ7_add_right hd_EP3 (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hdO),
      h7LocQ7_zsmul_right 2 (hdB .P5 (by decide) (by decide)), h7LocQ7_zsmul_right 2 (hdB .P4 (by decide) (by decide)),
      h7LocQ7_zsmul_right 2 (hdB .P2 (by decide) (by decide)), h7LocQ7_zsmul_right 3 (hdB .P1 (by decide) (by decide)),
      h7LocQ7_zsmul_right 2 hdO]
    have hG2 := trueGlobalQ2_P3_eq
    have hEP3_eq : (8 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P4) + (9 : ℤ) • (baseAltQ7 .P2 - baseAltQ7 .P4) + (2 : ℤ) • (baseAltQ7 .P2 - baseAltQ7 .P5) =
        (8 : ℤ) • (baseDiv0Q7 .P1 - baseDiv0Q7 .P4) + (9 : ℤ) • (baseDiv0Q7 .P2 - baseDiv0Q7 .P4) + (2 : ℤ) • (baseDiv0Q7 .P2 - baseDiv0Q7 .P5) := by
      apply Subtype.ext; ext v
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, baseAltQ7, baseDiv0Q7,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    have hsum3 : h7LocQ7 (baseDiv0Q7 .P3) (∑ j : Fin 3, ⟨tinyDiv [(t3P3_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) =
        ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P3) ⟨tinyDiv [(t3P3_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three,
        h7LocQ7_add_right (disjoint_support_add (hdT (t3P3_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P3_B3 1) (m0_3 1) (by decide) (by decide))) (hdT (t3P3_B3 2) (m0_3 2) (by decide) (by decide)),
        h7LocQ7_add_right (hdT (t3P3_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P3_B3 1) (m0_3 1) (by decide) (by decide))]
    have hsum2 : h7LocQ7 (baseDiv0Q7 .P3) (∑ j : Fin 3, ⟨tinyDiv [(t2P3_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) =
        ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P3) ⟨tinyDiv [(t2P3_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three,
        h7LocQ7_add_right (disjoint_support_add (hdT (t2P3_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P3_B3 1) (m0_2 1) (by decide) (by decide))) (hdT (t2P3_B3 2) (m0_2 2) (by decide) (by decide)),
        h7LocQ7_add_right (hdT (t2P3_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P3_B3 1) (m0_2 1) (by decide) (by decide))]
    rw [hEP3_eq, hsum3, hsum2]; push_cast; linear_combination hG2
  have hpq0 : ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) = (3607 : ℚ_[7]) / 340 := by
    have hev0 : ∀ p : PowerSeries ℤ_[7], evalPS 0 (dvd_zero 7) p = PowerSeries.constantCoeff p := fun p => evalPSFun_zero_arg p
    rw [hev0 pU2, hev0 qU2]
    have hP3c0 : algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P3).xPS) = 1 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P3).yPS) = 0 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P3).zPS) = 1 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P3).coeff0_coords.1]; simp [diskSpec]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P3).coeff0_coords.2.1]; simp [diskSpec]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P3).coeff0_coords.2.2]; simp [diskSpec]
    have hf3P0_0 : ((PowerSeries.constantCoeff f3P0PS : ℤ_[7]) : ℚ_[7]) = (-90175 : ℚ_[7]) / 11374 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA3 1 0 0)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA30_rat, map_one, map_zero, map_one, map_zero,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t3P3_fA0Q 1 0 0 = (-90175 : ℚ) / 11374)
    have hf2P0_0 : ((PowerSeries.constantCoeff f2P0PS : ℤ_[7]) : ℚ_[7]) = (3 : ℚ_[7]) / 5 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA2 1 0 0)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA20_rat, map_one, map_zero, map_one, map_zero,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P3_fA0Q 1 0 0 = (3 : ℚ) / 5)
    have hf3Q_0 : ((PowerSeries.constantCoeff f3QPS : ℤ_[7]) : ℚ_[7]) = (57375 : ℚ_[7]) / 5687 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA3 _ _ _)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA30_rat, hP3c0.1, hP3c0.2.1, hP3c0.2.2,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t3P3_fA0Q 1 0 1 = (57375 : ℚ) / 5687)
    have hf2Q_0 : ((PowerSeries.constantCoeff f2QPS : ℤ_[7]) : ℚ_[7]) = (-9 : ℚ_[7]) / 5 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA2 _ _ _)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA20_rat, hP3c0.1, hP3c0.2.1, hP3c0.2.2,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P3_fA0Q 1 0 1 = (-9 : ℚ) / 5)
    have hg5_0 : ((PowerSeries.constantCoeff g5PS : ℤ_[7]) : ℚ_[7]) = 3 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff g5PS) = 3
      simp only [g5PS, qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hP3c0.1, hP3c0.2.1, hP3c0.2.2]; norm_num
    have hf4_0 : ((PowerSeries.constantCoeff f4PS : ℤ_[7]) : ℚ_[7]) = -2 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff f4PS) = -2
      simp only [f4PS, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hP3c0.1, hP3c0.2.1, hP3c0.2.2]; norm_num
    have hz_0 : ((PowerSeries.constantCoeff (diskSpec .P3).zPS : ℤ_[7]) : ℚ_[7]) = 1 := hP3c0.2.2
    simp only [pU2, qU2, map_neg, map_mul, PadicInt.coe_neg, PadicInt.coe_mul, hf3P0_0, hf2Q_0, hg5_0, hqXmYmZ_c0,
      hf3Q_0, hf2P0_0, hf4_0, hqXmZ_c0, hz_0]
    norm_num [p3_xmz_Q2, p3_xmyz_Q2]
  have hlog_sum : log7 ((-340 : ℚ_[7]) / 3607) + log7 ((3607 : ℚ_[7]) / 340) = 0 := by
    rw [← log7_mul (by norm_num) (by norm_num), show ((-340 : ℚ_[7]) / 3607) * ((3607 : ℚ_[7]) / 340) = -1 by norm_num, log7_neg_one_eq_zero]
  rw [hpq0]; linear_combination hloc_u.symm + hlead + hlog_sum

private lemma p3_H2_zero
    (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2))
    (h2 : qcH2 .P3 m T2_div T3_div hT2.deg hT3.deg = 0)
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P3_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P3_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P3_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P3_B3 j)))) ≠ 0)
    (hf2Q_5 : toModSer5 (Stage2.evalV 3 fA2 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) = p3_f2Q_5)
    (hf2P0_5 : toModSer5 (Stage2.evalV 3 fA2 1 0 0) = p3_f2P0_5)
    (hf3Q_5 : toModSer5 (Stage2.evalV 3 fA3 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) = p3_f3Q_5)
    (hf3P0_5 : toModSer5 (Stage2.evalV 3 fA3 1 0 0) = p3_f3P0_5)
    (hg5_5 : toModSer5 (qcG5Prim (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) = p3_g5_5)
    (hf4_5 : toModSer5 (qcF4Prim (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) = p3_f4_5)
    (hz_5 : toModSer5 (diskSpec .P3).zPS = p3_z_5)
    (hT2_all :
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) : ℚ_[7]) ≠ 0 →
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7]) ≠ 0 →
      let mB : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P3_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2P3_m4 j) (t2P3_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .P3 m).1.support (subD0Q7 3 T2_div hT2.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .P3 m) (subD0Q7 3 T2_div hT2.deg) =
        log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) : ℚ_[7]) /
          (((diskParam .P3 m).1 : ℚ_[7]) + (diskParam .P3 m).2.1 + (diskParam .P3 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7])) +
        (([0, 3].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P3 m) baseOffsetQ7 +
        ([0, 3].map (fun l => h7LocQ7 (ptDiv0Q7 .P3 m) (rlineWDiv l))).sum -
        (([] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 (t2P3_B3 j)) + h7LocQ7 (ptDiv0Q7 .P3 m) ⟨tinyDiv [(t2P3_B3 j, mB j, 0)], degDiv_tinyDiv _⟩))
    (hT3_all :
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) : ℚ_[7]) ≠ 0 →
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7]) ≠ 0 →
      let mB : Fin 3 → ℤ_[7] := fun j => m0_3 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA3 (t3P3_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3P3_m4 j) (t3P3_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .P3 m).1.support (subD0Q7 4 T3_div hT3.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .P3 m) (subD0Q7 4 T3_div hT3.deg) =
        log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) : ℚ_[7]) /
          (((diskParam .P3 m).1 : ℚ_[7]) + (diskParam .P3 m).2.1 + (diskParam .P3 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7])) +
        ((([] : List (Fin 4)).length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P3 m) baseOffsetQ7 +
        (([] : List (Fin 4)).map (fun l => h7LocQ7 (ptDiv0Q7 .P3 m) (rlineWDiv l))).sum -
        ([(.P1, (2 : ℤ)), (.P5, 3)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 (t3P3_B3 j)) + h7LocQ7 (ptDiv0Q7 .P3 m) ⟨tinyDiv [(t3P3_B3 j, mB j, 0)], degDiv_tinyDiv _⟩))
    (qXmZ qXmYmZ : PowerSeries ℤ_[7])
    (hqXmZ_u : PadicInt.toZMod (PowerSeries.constantCoeff qXmZ) ≠ 0)
    (hqXmYmZ_u : PadicInt.toZMod (PowerSeries.constantCoeff qXmYmZ) ≠ 0)
    (hxmz_ev : evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec .P3).xPS - (diskSpec .P3).zPS) = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) qXmZ)
    (hxmyz_ev : evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec .P3).xPS - (diskSpec .P3).yPS - (diskSpec .P3).zPS) = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) qXmYmZ) :
    let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
    let f2P0PS := Stage2.evalV 3 fA2 1 0 0
    let f3QPS := Stage2.evalV 3 fA3 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
    let f3P0PS := Stage2.evalV 3 fA3 1 0 0
    let g5PS := qcG5Prim (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
    let f4PS := qcF4Prim (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
    let pU2 := -(f3P0PS * f2QPS * g5PS * qXmYmZ)
    let qU2 := f3QPS * f2P0PS * f4PS * qXmZ * (diskSpec .P3).zPS
    let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P3_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : Fin 3 → ℤ_[7] := fun j => m0_3 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA3 (t3P3_B3 j) (m0_3 j) (h0_3 j) (h1_3 j));
    (-trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P3 m)))) +
    log7 ((evalPS (7 * m) (dvd_mul_right 7 m) pU2 : ℚ_[7]) / (evalPS (7 * m) (dvd_mul_right 7 m) qU2 : ℚ_[7])) +
    2 * h7LocQ7 (ptDiv0Q7 .P3 m) baseOffsetQ7 +
    h7LocQ7 (ptDiv0Q7 .P3 m) (WBasisQ7 2) +
    3 * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .P1) -
    2 * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .P2) +
    2 * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .P4) +
    2 * h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .P5) +
    h7LocQ7 (ptDiv0Q7 .P3 m) (baseAltQ7 .V1) +
    (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P3 m) ⟨tinyDiv [(t3P3_B3 j, mB3 j, 0)], degDiv_tinyDiv _⟩) -
    (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P3 m) ⟨tinyDiv [(t2P3_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩) = 0 := by
  intro f2QPS f2P0PS f3QPS f3P0PS g5PS f4PS pU2 qU2 mB2 mB3
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let p := diskParam .P3 m
  have h7m_ne : ((7 * m : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
  have hne_u : ∀ (q : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0 →
      (ev q : ℚ_[7]) ≠ 0 := fun q hq h0 =>
    hq (by rw [← toZMod_evalPS (dvd_mul_right 7 m) q, PadicInt.coe_eq_zero.mp h0, map_zero])
  have hf2Q_u : PadicInt.toZMod (PowerSeries.constantCoeff f2QPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2QPS).c0 ≠ 0; rw [hf2Q_5]; decide
  have hf2P0_u : PadicInt.toZMod (PowerSeries.constantCoeff f2P0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2P0PS).c0 ≠ 0; rw [hf2P0_5]; decide
  have hf3Q_u : PadicInt.toZMod (PowerSeries.constantCoeff f3QPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f3QPS).c0 ≠ 0; rw [hf3Q_5]; decide
  have hf3P0_u : PadicInt.toZMod (PowerSeries.constantCoeff f3P0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f3P0PS).c0 ≠ 0; rw [hf3P0_5]; decide
  have hg5_u : PadicInt.toZMod (PowerSeries.constantCoeff g5PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 g5PS).c0 ≠ 0; rw [hg5_5]; decide
  have hf4_u : PadicInt.toZMod (PowerSeries.constantCoeff f4PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f4PS).c0 ≠ 0; rw [hf4_5]; decide
  have hz_u : PadicInt.toZMod (PowerSeries.constantCoeff (diskSpec .P3).zPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 (diskSpec .P3).zPS).c0 ≠ 0; rw [hz_5]; decide
  rcases hT2_all (hne_u f2QPS hf2Q_u) (hne_u f2P0PS hf2P0_u) with ⟨_, hd_T2, hv_T2⟩
  rcases hT3_all (hne_u f3QPS hf3Q_u) (hne_u f3P0PS hf3P0_u) with ⟨_, hd_T3, hv_T3⟩
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .P3 .P1 (by decide) (by decide) m
  have hd_P2 := disjoint_ptDiv0Q7_baseAltQ7 .P3 .P2 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .P3 .P4 (by decide) (by decide) m
  have hd_2P2 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P2
  have hd_2P4 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P4
  have hd_a := disjoint_support_sub hd_T3 hd_T2
  have hd_b := disjoint_support_sub hd_a hd_P1
  have hd_c := disjoint_support_add hd_b hd_2P2
  have h2' := h2; unfold qcH2 at h2'
  rw [Eclean2Q7_eq, h7LocQ7_sub_right hd_c hd_2P4, h7LocQ7_add_right hd_b hd_2P2,
    h7LocQ7_sub_right hd_a hd_P1, h7LocQ7_sub_right hd_T3 hd_T2,
    h7LocQ7_zsmul_right 2 hd_P2, h7LocQ7_zsmul_right 2 hd_P4, hv_T3, hv_T2] at h2'
  have hlog_comb :
      -log7 (((ev f3QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7])) +
      log7 (((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7])) +
      log7 (qcPsi2Q7 .P3 m) =
      log7 ((ev pU2 : ℚ_[7]) / (ev qU2 : ℚ_[7])) := by
    have hl1_ne : ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P3 m
    have hf2Q_ne := hne_u f2QPS hf2Q_u; have hf2P0_ne := hne_u f2P0PS hf2P0_u
    have hf3Q_ne := hne_u f3QPS hf3Q_u; have hf3P0_ne := hne_u f3P0PS hf3P0_u
    have hg5_ne := hne_u g5PS hg5_u; have hf4_ne := hne_u f4PS hf4_u; have hz_ne := hne_u (diskSpec .P3).zPS hz_u
    have hqXmZ_ne := hne_u qXmZ hqXmZ_u; have hqXmYmZ_ne := hne_u qXmYmZ hqXmYmZ_u
    have hp2N : ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        -((ev g5PS : ℚ_[7]) * (ev ((diskSpec .P3).xPS - (diskSpec .P3).yPS - (diskSpec .P3).zPS) : ℚ_[7])) := by
      have h : qcPsi2Num p.1 p.2.1 p.2.2 = -(ev g5PS * ev ((diskSpec .P3).xPS - (diskSpec .P3).yPS - (diskSpec .P3).zPS)) := by
        simp only [ev, p, qcPsi2Num, g5PS, qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_neg, PadicInt.coe_mul]
    have hp2D : ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev f4PS : ℚ_[7]) * (ev ((diskSpec .P3).xPS - (diskSpec .P3).zPS) : ℚ_[7]) * (ev (diskSpec .P3).zPS : ℚ_[7]) := by
      have h : qcPsi2Den p.1 p.2.1 p.2.2 = ev f4PS * ev ((diskSpec .P3).xPS - (diskSpec .P3).zPS) * ev (diskSpec .P3).zPS := by
        simp only [ev, p, qcPsi2Den, f4PS, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul]
    have hA_ne : ((ev f3QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf3Q_ne (pow_ne_zero 3 hl1_ne)) hf3P0_ne
    have hB_ne : ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf2Q_ne (pow_ne_zero 3 hl1_ne)) hf2P0_ne
    have hD_ne : qcPsi2Q7 .P3 m ≠ 0 := by
      unfold qcPsi2Q7; dsimp only; change ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0
      rw [hp2N, hp2D, show ev ((diskSpec .P3).xPS - (diskSpec .P3).yPS - (diskSpec .P3).zPS) = (7 * m) ^ 1 * ev qXmYmZ from hxmyz_ev,
        show ev ((diskSpec .P3).xPS - (diskSpec .P3).zPS) = (7 * m) ^ 1 * ev qXmZ from hxmz_ev]
      simp only [PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hg5_ne (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqXmYmZ_ne)))
        (mul_ne_zero (mul_ne_zero hf4_ne (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqXmZ_ne)) hz_ne)
    rw [← log7_inv, ← log7_mul (inv_ne_zero hA_ne) hB_ne, ← log7_mul (mul_ne_zero (inv_ne_zero hA_ne) hB_ne) hD_ne]
    congr 1; unfold qcPsi2Q7; dsimp only
    change (((ev f3QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7]))⁻¹ * _ *
      (((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) = _
    rw [hp2N, hp2D, show ev ((diskSpec .P3).xPS - (diskSpec .P3).yPS - (diskSpec .P3).zPS) = (7 * m) ^ 1 * ev qXmYmZ from hxmyz_ev,
      show ev ((diskSpec .P3).xPS - (diskSpec .P3).zPS) = (7 * m) ^ 1 * ev qXmZ from hxmz_ev]
    simp only [pU2, qU2, map_neg, map_mul, PadicInt.coe_neg, PadicInt.coe_mul, PadicInt.coe_pow]
    exact (by
      intro v7m vl1 vf2Q vf2P0 vf3Q vf3P0 vg5 vf4 vz vqXmZ vqXmYmZ
        (h1 : v7m ≠ 0) (h2 : vl1 ≠ 0) (h3 : vf2Q ≠ 0) (h4 : vf2P0 ≠ 0) (h5 : vf3Q ≠ 0) (h6 : vf3P0 ≠ 0)
        (h7 : vg5 ≠ 0) (h8 : vf4 ≠ 0) (h9 : vz ≠ 0) (h10 : vqXmZ ≠ 0) (h11 : vqXmYmZ ≠ 0)
      field_simp :
      ∀ (v7m vl1 vf2Q vf2P0 vf3Q vf3P0 vg5 vf4 vz vqXmZ vqXmYmZ : ℚ_[7]),
        v7m ≠ 0 → vl1 ≠ 0 → vf2Q ≠ 0 → vf2P0 ≠ 0 → vf3Q ≠ 0 → vf3P0 ≠ 0 →
        vg5 ≠ 0 → vf4 ≠ 0 → vz ≠ 0 → vqXmZ ≠ 0 → vqXmYmZ ≠ 0 →
        ((vf3Q / vl1 ^ 3 / vf3P0)⁻¹) * (vf2Q / vl1 ^ 3 / vf2P0) *
        ((-(vg5 * (v7m ^ 1 * vqXmYmZ))) / (vf4 * (v7m ^ 1 * vqXmZ) * vz)) =
        (-(vf3P0 * vf2Q * vg5 * vqXmYmZ)) / (vf3Q * vf2P0 * vf4 * vqXmZ * vz))
      _ _ _ _ _ _ _ _ _ _ _ h7m_ne hl1_ne hf2Q_ne hf2P0_ne hf3Q_ne hf3P0_ne hg5_ne hf4_ne hz_ne hqXmZ_ne hqXmYmZ_ne
  dsimp only [ev, p, f2QPS, f2P0PS, f3QPS, f3P0PS, mB2, mB3] at hlog_comb h2' ⊢
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    rlineWDiv_three, show rlineWDiv 0 = 0 from rfl, h7LocQ7_zero_right, add_zero, zero_add, Fin.sum_univ_three,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero, Int.cast_ofNat] at h2' ⊢
  rw [show baseAltQ7 (t3P3_B3 0) = baseAltQ7 .V0 from rfl, show baseAltQ7 (t3P3_B3 1) = baseAltQ7 .V1 from rfl,
    show baseAltQ7 (t3P3_B3 2) = baseAltQ7 .V3 from rfl, show baseAltQ7 (t2P3_B3 0) = baseAltQ7 .P5 from rfl,
    show baseAltQ7 (t2P3_B3 1) = baseAltQ7 .V0 from rfl, show baseAltQ7 (t2P3_B3 2) = baseAltQ7 .V3 from rfl] at h2'
  linear_combination h2' - hlog_comb

private lemma p3_g2_mod49
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P3_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P3_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P3_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P3_B3 j)))) ≠ 0)
    (hm4_2 : ∀ j, PadicInt.toZModPow 4 (m0_2 j) = (t2P3_m4 j : ZMod (7 ^ 4)))
    (hs5_2 : ∀ j, toModSer5 (henselRootPSFrom 3 fA2 (t2P3_B3 j) (m0_2 j) (h0_2 j) (h1_2 j)) = t2P3_s5 j)
    (hm4_3 : ∀ j, PadicInt.toZModPow 4 (m0_3 j) = (t3P3_m4 j : ZMod (7 ^ 4)))
    (hs5_3 : ∀ j, toModSer5 (henselRootPSFrom 3 fA3 (t3P3_B3 j) (m0_3 j) (h0_3 j) (h1_3 j)) = t3P3_s5 j)
    (pU2 qU2 : PowerSeries ℤ_[7])
    (hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0)
    (hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0)
    (hpU2_M2 : toModSerN 2 pU2 = p3_pU2_2) (hqU2_M2 : toModSerN 2 qU2 = p3_qU2_2) (mm : ℤ_[7]) :
    let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P3_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : Fin 3 → ℤ_[7] := fun j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P3_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
    mod5To49 (PadicInt.toZModPow 5 (
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P3 mm))) +
      log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) +
      2 * h7LocQ7 (ptDiv0Q7 .P3 mm) baseOffsetQ7 +
      h7LocQ7 (ptDiv0Q7 .P3 mm) (WBasisQ7 2) +
      3 * h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .P1) -
      2 * h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .P2) +
      2 * h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .P4) +
      2 * h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .P5) +
      h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .V1) +
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P3 mm) ⟨tinyDiv [(t3P3_B3 j, mB3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P3 mm) ⟨tinyDiv [(t2P3_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩)) =
    p3H2_49 (mod5To49 (PadicInt.toZModPow 5 mm)) := by
  intro mB2 mB3
  have hm3 : ∀ j : Fin 3, mod5To49 (PadicInt.toZModPow 5 (mB3 j)) =
      henselM49 (t3P3_m4 j) (t3P3_s5 j) (mod5To49 (PadicInt.toZModPow 5 mm)) := fun j =>
    mod5To49_hensel_root 3 (t3P3_B3 j) fA3 (m0_3 j) (h0_3 j) (h1_3 j) (t3P3_m4 j) (t3P3_s5 j) (hm4_3 j) (hs5_3 j) mm
  have hm2 : ∀ j : Fin 3, mod5To49 (PadicInt.toZModPow 5 (mB2 j)) =
      henselM49 (t2P3_m4 j) (t2P3_s5 j) (mod5To49 (PadicInt.toZModPow 5 mm)) := fun j =>
    mod5To49_hensel_root 3 (t2P3_B3 j) fA2 (m0_2 j) (h0_2 j) (h1_2 j) (t2P3_m4 j) (t2P3_s5 j) (hm4_2 j) (hs5_2 j) mm
  simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, Fin.sum_univ_three,
    toZModPow5_trueGlobalQ2_disk, mod5To49_globalQ2Disk5,
    mod5To49_log7_unit_div_N2 hpU2_u hqU2_u hpU2_M2 hqU2_M2,
    toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To49_h7TinyBaseOffset5,
    toZModPow5_h7LocQ7_ptDiv0_WBasis, mod5To49_h7TinyW5,
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P3 .P1 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P3 .P2 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P3 .P4 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P3 .P5 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P3 .V1 (by decide) (by decide),
    mod5To49_h7TinyBaseAlt5]
  rw [mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P3 (t3P3_B3 0) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P3 (t3P3_B3 1) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P3 (t3P3_B3 2) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P3 (t2P3_B3 0) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P3 (t2P3_B3 1) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P3 (t2P3_B3 2) (by decide) (by decide),
    hm3 0, hm3 1, hm3 2, hm2 0, hm2 1, hm2 2]
  rw [show t3P3_B3 0 = .V0 from rfl, show t3P3_B3 1 = .V1 from rfl, show t3P3_B3 2 = .V3 from rfl,
    show t2P3_B3 0 = .P5 from rfl, show t2P3_B3 1 = .V0 from rfl, show t2P3_B3 2 = .V3 from rfl]
  unfold p3H2_49 p3Base49 p3Tiny49 p3Off49 p3W49; ring

private lemma p3_S2_series
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P3_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P3_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P3_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P3_B3 j)))) ≠ 0)
    (pU2 qU2 : PowerSeries ℤ_[7])
    (hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0)
    (hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0) :
    let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P3_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P3_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
    let g2 : ℤ_[7] → ℤ_[7] := fun mm =>
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P3 mm))) +
      log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) +
      2 * h7LocQ7 (ptDiv0Q7 .P3 mm) baseOffsetQ7 +
      h7LocQ7 (ptDiv0Q7 .P3 mm) (WBasisQ7 2) +
      3 * h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .P1) -
      2 * h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .P2) +
      2 * h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .P4) +
      2 * h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .P5) +
      h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .V1) +
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P3 mm) ⟨tinyDiv [(t3P3_B3 j, mB3 mm j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P3 mm) ⟨tinyDiv [(t2P3_B3 j, mB2 mm j, 0)], degDiv_tinyDiv _⟩
    let C2_0 : ℤ_[7] :=
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P3 0))) +
      log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) +
      2 * h7LocQ7 (baseDiv0Q7 .P3) baseOffsetQ7 +
      h7LocQ7 (baseDiv0Q7 .P3) (WBasisQ7 2) +
      3 * h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .P1) -
      2 * h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .P2) +
      2 * h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .P4) +
      2 * h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .P5) +
      h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 .V1) +
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P3) ⟨tinyDiv [(t3P3_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P3) ⟨tinyDiv [(t2P3_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩
    Nonempty { S2 : QcSeries g2 // S2.c 0 = C2_0 } := by
  intro mB2 mB3 g2 C2_0
  let S_t3 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P3 mm) ⟨tinyDiv [(t3P3_B3 j, mB3 mm j, m0_3 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P3, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(t3P3_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P3 (t3P3_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_3 j)
      (henselRootPSFrom 3 fA3 (t3P3_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P3 (t3P3_B3 j) (by fin_cases j <;> decide) (m0_3 j))
  let S_t2 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P3 mm) ⟨tinyDiv [(t2P3_B3 j, mB2 mm j, m0_2 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P3, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(t2P3_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P3 (t2P3_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_2 j)
      (henselRootPSFrom 3 fA2 (t2P3_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P3 (t2P3_B3 j) (by fin_cases j <;> decide) (m0_2 j))
  let S2_var :=
    ((((((((((qcSeries_trueGlobalQ2_sub_base .P3).neg.add
      ((QcSeries.ofLog7UnitDiv pU2 qU2 hpU2_u hqU2_u).sub (QcSeries.const (log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])))))).add
      ((qcSeries_tiny_baseOffset_zero .P3).zsmul 2)).add
      (qcSeries_tiny_WBasis 2 .P3)).add
      ((qcSeries_tiny_baseAlt_zero .P3 .P1 (by decide)).zsmul 3)).sub
      ((qcSeries_tiny_baseAlt_zero .P3 .P2 (by decide)).zsmul 2)).add
      ((qcSeries_tiny_baseAlt_zero .P3 .P4 (by decide)).zsmul 2)).add
      ((qcSeries_tiny_baseAlt_zero .P3 .P5 (by decide)).zsmul 2)).add
      (qcSeries_tiny_baseAlt_zero .P3 .V1 (by decide))).add
      (QcSeries.fin3Sum _ S_t3)).sub (QcSeries.fin3Sum _ S_t2)
  let S2 : QcSeries g2 := ((QcSeries.const C2_0).add S2_var).cast (by
    funext mm; dsimp only [g2, C2_0]
    have hsO := h7LocQ7_ptDiv0_split_base_tiny .P3 mm baseOffsetQ7 (disjoint_ptDiv0Q7_baseOffsetQ7 .P3 0)
      (disjoint_tinyDiv1_baseOffsetQ7 .P3 mm 0)
    have hsW2 := h7LocQ7_ptDiv0_split_base_tiny .P3 mm (WBasisQ7 2) (disjoint_baseDiv0Q7_WBasisQ7 .P3 2) (disjoint_tinyDiv1_WBasisQ7 .P3 mm 2)
    have hsB : ∀ (B : Disk11) (hB3 : B ≠ .P3) (hB0 : B ≠ .P0),
        h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 B) = h7LocQ7 (baseDiv0Q7 .P3) (baseAltQ7 B) +
        h7LocQ7 ⟨tinyDiv [(.P3, mm, 0)], degDiv_tinyDiv _⟩ (baseAltQ7 B) := fun B hB3 hB0 =>
      h7LocQ7_ptDiv0_split_base_tiny .P3 mm (baseAltQ7 B) (disjoint_ptDiv0Q7_baseAltQ7 .P3 B hB3.symm hB0 0)
        (disjoint_tinyDiv1_baseAltQ7 .P3 B hB3.symm mm 0)
    have hsT : ∀ (B : Disk11) (hB3 : B ≠ .P3) (hB0 : B ≠ .P0) (mB m0 : ℤ_[7]),
        h7LocQ7 (ptDiv0Q7 .P3 mm) ⟨tinyDiv [(B, mB, 0)], degDiv_tinyDiv _⟩ =
        h7LocQ7 (ptDiv0Q7 .P3 mm) ⟨tinyDiv [(B, mB, m0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 (baseDiv0Q7 .P3) ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 ⟨tinyDiv [(.P3, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ := fun B hB3 hB0 mB m0 =>
      h7LocQ7_ptDiv0_tiny_split_m0 .P3 B hB3 hB0 mm mB m0
    simp only [hsO, hsW2,
      hsB .P1 (by decide) (by decide), hsB .P2 (by decide) (by decide), hsB .P4 (by decide) (by decide),
      hsB .P5 (by decide) (by decide), hsB .V1 (by decide) (by decide),
      Fin.sum_univ_three,
      hsT (t3P3_B3 0) (by decide) (by decide) (mB3 mm 0) (m0_3 0),
      hsT (t3P3_B3 1) (by decide) (by decide) (mB3 mm 1) (m0_3 1),
      hsT (t3P3_B3 2) (by decide) (by decide) (mB3 mm 2) (m0_3 2),
      hsT (t2P3_B3 0) (by decide) (by decide) (mB2 mm 0) (m0_2 0),
      hsT (t2P3_B3 1) (by decide) (by decide) (mB2 mm 1) (m0_2 1),
      hsT (t2P3_B3 2) (by decide) (by decide) (mB2 mm 2) (m0_2 2)]
    ring)
  refine ⟨⟨S2, ?_⟩⟩
  change C2_0 + S2_var.c 0 = C2_0
  have hvar0 : S2_var.c 0 = 0 := by
    rw [QcSeries.c0_eq_eval_zero]
    have htz : (⟨tinyDiv [(.P3, (0 : ℤ_[7]), 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 :=
      Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
    have htzB : ∀ (B : Disk11) (x : ℤ_[7]),
        (⟨tinyDiv [(B, x, x)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 := fun B x =>
      Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
    simp only [htz, h7LocQ7_zero_left, sub_self, neg_zero, add_zero, zero_mul, mul_zero,
      Fin.sum_univ_three, htzB, h7LocQ7_zero_right, mB2, mB3]
  rw [hvar0, add_zero]

theorem disk_P3_elim (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div T2_0 T3_0 : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2))
    (hT2_0 : IsChowWDiv 3 T2_0 (t2DenW (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2))
    (hT3_0 : IsChowWDiv 4 T3_0 (qcT3DenW (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P3 0).1 (diskParam .P3 0).2.1 (diskParam .P3 0).2.2))
    (hHess : qcHessPrim (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2 ≠ 0)
    (hDx : qfDx (diskParam .P3 m).1 (diskParam .P3 m).2.1 (diskParam .P3 m).2.2 ≠ 0)
    (h1 : qcH1 .P3 m T2_div hT2.deg = 0)
    (h2 : qcH2 .P3 m T2_div T3_div hT2.deg hT3.deg = 0) : False := by
  classical
  have hH1_49 := p3_H1_zero m hm T2_div hT2 hHess hDx h1
  rcases t2P3_cert with ⟨vA2, hM2, m0_2, h0_2, h1_2, hfA2_5, hm4_2, hs5_2, hfA20_rat, hdiv20_all, hT2_all⟩
  rcases t3P3_cert with ⟨vA3, hM3, m0_3, h0_3, h1_3, hfA3_5, hm4_3, hs5_3, hfA30_rat, hdiv30_all, hT3_all⟩
  let fA2 := chowMovingF 0 (t2PwPS .P3 0) vA2 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P3_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P3_b s)) hM2
  let fA3 := chowMovingF 0 (t3PwPS .P3 0) vA3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P3_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P3_b s)) hM3
  rcases toModSer5_coords .P3 with ⟨hx5, hy5, hz5⟩
  have hf2Q_5 : toModSer5 (Stage2.evalV 3 fA2 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) = p3_f2Q_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P3_fA5 from funext hfA2_5, hx5, hy5, hz5]; decide +kernel
  have hf2P0_5 : toModSer5 (Stage2.evalV 3 fA2 1 0 0) = p3_f2P0_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P3_fA5 from funext hfA2_5, map_one, map_zero]; decide +kernel
  have hf3Q_5 : toModSer5 (Stage2.evalV 3 fA3 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) = p3_f3Q_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA3 = t3P3_fA5 from funext hfA3_5, hx5, hy5, hz5]; decide +kernel
  have hf3P0_5 : toModSer5 (Stage2.evalV 3 fA3 1 0 0) = p3_f3P0_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA3 = t3P3_fA5 from funext hfA3_5, map_one, map_zero]; decide +kernel
  have hg5_5 : toModSer5 (qcG5Prim (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) = p3_g5_5 := by
    simp only [qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hx5, hy5, hz5]; decide +kernel
  have hf4_5 : toModSer5 (qcF4Prim (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS) = p3_f4_5 := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hx5, hy5, hz5]; decide +kernel
  have hz_5 : toModSer5 (diskSpec .P3).zPS = p3_z_5 := by rw [hz5]; decide +kernel
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p3_xmz_Q2 p3_xmz_Q2_eq (by decide) p3_xmz_M5 p3_xmz_M5_eq (by decide) with
    ⟨hxmz_lt, hqXmZ_u, hqXmZ_M4, hqXmZ_c0, hxmz_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p3_xmyz_Q2 p3_xmyz_Q2_eq (by decide) p3_xmyz_M5 p3_xmyz_M5_eq (by decide) with
    ⟨hxmyz_lt, hqXmYmZ_u, hqXmYmZ_M4, hqXmYmZ_c0, hxmyz_ev⟩
  let qXmZ := divXPowPS 1 _ hxmz_lt
  let qXmYmZ := divXPowPS 1 _ hxmyz_lt
  let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
  let f2P0PS := Stage2.evalV 3 fA2 1 0 0
  let f3QPS := Stage2.evalV 3 fA3 (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
  let f3P0PS := Stage2.evalV 3 fA3 1 0 0
  let g5PS := qcG5Prim (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
  let f4PS := qcF4Prim (diskSpec .P3).xPS (diskSpec .P3).yPS (diskSpec .P3).zPS
  let pU2 := -(f3P0PS * f2QPS * g5PS * qXmYmZ)
  let qU2 := f3QPS * f2P0PS * f4PS * qXmZ * (diskSpec .P3).zPS
  have hpU2_M2 : toModSerN 2 pU2 = p3_pU2_2 := by
    dsimp only [pU2, f3P0PS, f2QPS, g5PS, qXmYmZ]
    simp only [map_neg, map_mul, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf3P0_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf2Q_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hg5_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 4) hqXmYmZ_M4]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU2_M2 : toModSerN 2 qU2 = p3_qU2_2 := by
    dsimp only [qU2, f3QPS, f2P0PS, f4PS, qXmZ]
    simp only [map_mul, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf3Q_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf2P0_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf4_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 4) hqXmZ_M4,
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hz_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU2) = p3_pU2_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hpU2_M2
    rw [hc]; decide
  have hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU2) = p3_qU2_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hqU2_M2
    rw [hc]; decide
  let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P3_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
  let mB3 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P3_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
  let g : ℤ_[7] → ℤ_[7] := fun mm =>
    -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P3 mm))) +
    log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) +
    2 * h7LocQ7 (ptDiv0Q7 .P3 mm) baseOffsetQ7 +
    h7LocQ7 (ptDiv0Q7 .P3 mm) (WBasisQ7 2) +
    3 * h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .P1) -
    2 * h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .P2) +
    2 * h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .P4) +
    2 * h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .P5) +
    h7LocQ7 (ptDiv0Q7 .P3 mm) (baseAltQ7 .V1) +
    ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P3 mm) ⟨tinyDiv [(t3P3_B3 j, mB3 mm j, 0)], degDiv_tinyDiv _⟩ -
    ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P3 mm) ⟨tinyDiv [(t2P3_B3 j, mB2 mm j, 0)], degDiv_tinyDiv _⟩
  rcases p3_S2_series fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3 pU2 qU2 hpU2_u hqU2_u with ⟨⟨S, hS0⟩⟩
  have hc0 : S.c 0 = 0 := by
    rw [hS0]
    exact p3_c0_zero fA2 fA3 m0_2 m0_3 T2_0 T3_0 hT2_0 hT3_0 hfA20_rat hfA30_rat
      (hdiv20_all T2_0 hT2_0) (hdiv30_all T3_0 hT3_0) qXmZ qXmYmZ hqXmZ_c0 hqXmYmZ_c0
  have hmod49 : ∀ mm : ℤ_[7], mod5To49 (PadicInt.toZModPow 5 (g mm)) = p3H2_49 (mod5To49 (PadicInt.toZModPow 5 mm)) := fun mm =>
    p3_g2_mod49 fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3 hm4_2 hs5_2 hm4_3 hs5_3 pU2 qU2 hpU2_u hqU2_u hpU2_M2 hqU2_M2 mm
  have hg_m : g m = 0 :=
    p3_H2_zero m hm T2_div T3_div hT2 hT3 h2 fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3
      hf2Q_5 hf2P0_5 hf3Q_5 hf3P0_5 hg5_5 hf4_5 hz_5 (hT2_all m hm T2_div hT2) (hT3_all m hm T3_div hT3)
      qXmZ qXmYmZ hqXmZ_u hqXmYmZ_u (hxmz_ev m) (hxmyz_ev m)
  have hgdiff : PadicInt.toZModPow 2 (g 1) - PadicInt.toZModPow 2 (g (-1)) = 7 * (2 * (4 : ZMod (7 ^ 2))) := by
    rw [← mod5To49_toZModPow5 (g 1), ← mod5To49_toZModPow5 (g (-1)), hmod49 1, hmod49 (-1)]
    have h1 : mod5To49 (PadicInt.toZModPow 5 (1 : ℤ_[7])) = 1 := by rw [map_one, map_one]
    have hm1 : mod5To49 (PadicInt.toZModPow 5 (-1 : ℤ_[7])) = -1 := by rw [map_neg, map_one, map_neg, map_one]
    rw [h1, hm1]; exact p3_g1_mod49
  let f1 : ℤ_[7] → ℤ_[7] := fun mm => if mm = m then 0 else 1
  exact occupied_elim_direct_mod49 f1 g g S hc0 (fun _ _ h => h.2) p3H1_49 p3H2_49
    (fun mm _ h0 => by
      have heq : mm = m := by by_contra hne; simp [f1, hne] at h0
      subst heq; exact hH1_49)
    (fun mm _ h0 => by rw [← hmod49 mm, h0, map_zero, map_zero])
    p3_uniq_mod49 4 (by decide) hgdiff m hm ⟨by simp [f1], hg_m⟩

end BdmtvSplitCartan13.Stage4

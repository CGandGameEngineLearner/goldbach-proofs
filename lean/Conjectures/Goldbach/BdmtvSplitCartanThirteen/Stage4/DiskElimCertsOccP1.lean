import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP01Mov

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied Residue Disk `P1`
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ### Secant-Line `tanRes` `secP1` (`P1`, `A=P3`, `S1=P4`, `S2=P5`) -/
private def secP1_Lsec5 : Stage2.V 1 ModSer5 := Stage2.linFormV1 ⟨16806, 0, 0, 0, 0⟩ ⟨0, 16806, 16806, 3, 2⟩ ⟨1, 0, 0, 0, 0⟩
private def secP1_lsecP0_5 : ModSer5 := ⟨16806, 0, 0, 0, 0⟩
private def secP1_ltanA_5 : ModSer5 := ⟨1, 2, 16802, 16802, 11⟩
private def secP1_s5_1 : ModSer5 := ⟨0, 8404, 10505, 12604, 16674⟩
private def secP1_s5_2 : ModSer5 := ⟨0, 8408, 6290, 4230, 87⟩
private lemma secP1_hLsec5 (e : Stage2.ReducedMon 1) :
    toModSer5 (secLineV1 (PowerSeries.C (diskSpec .P3).x0) (PowerSeries.C (diskSpec .P3).y0)
      (PowerSeries.C (diskSpec .P3).z0) (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS e) = secP1_Lsec5 e := by
  rcases toModSer5_coords .P1 with ⟨hx, hy, hz⟩
  have hA : toModSer5 (PowerSeries.C (diskSpec .P3).x0) = ModSer5.ofConst (diskX5 .P3).c0 ∧ toModSer5 (PowerSeries.C (diskSpec .P3).y0) = ModSer5.ofConst (diskY5 .P3).c0 ∧ toModSer5 (PowerSeries.C (diskSpec .P3).z0) = ModSer5.ofConst (diskZ5 .P3).c0 := by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P3).1
      change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P3).coeff0_coords.1] at h0
      apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
    · have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P3).2.1
      change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P3).coeff0_coords.2.1] at h0
      apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
    · have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P3).2.2
      change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P3).coeff0_coords.2.2] at h0
      apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  unfold secLineV1 secP1_Lsec5
  rw [show toModSer5 (Stage2.linFormV1 _ _ _ e) = Stage2.linFormV1 (toModSer5 _) (toModSer5 _) (toModSer5 _) e from congrFun (mapV_linFormV1 toModSer5 _ _ _) e]
  simp only [map_sub, map_mul, hA.1, hA.2.1, hA.2.2, hx, hy, hz]; revert e; decide +kernel
private lemma secP1_hlsecP0 :
    toModSer5 ((PowerSeries.C (diskSpec .P3).y0) * (diskSpec .P1).zPS - (PowerSeries.C (diskSpec .P3).z0) * (diskSpec .P1).yPS) = secP1_lsecP0_5 := by
  rcases toModSer5_coords .P1 with ⟨_, hy, hz⟩
  have hyA : toModSer5 (PowerSeries.C (diskSpec .P3).y0) = ModSer5.ofConst (diskY5 .P3).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P3).2.1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P3).coeff0_coords.2.1] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  have hzA : toModSer5 (PowerSeries.C (diskSpec .P3).z0) = ModSer5.ofConst (diskZ5 .P3).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P3).2.2
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P3).coeff0_coords.2.2] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  simp only [map_sub, map_mul, hyA, hzA, hy, hz]; decide +kernel
private lemma secP1_hltanA :
    toModSer5 ((PowerSeries.C (diskSpec .P3).x0) * qfDx (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS +
      (PowerSeries.C (diskSpec .P3).y0) * qfDy (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS +
      (PowerSeries.C (diskSpec .P3).z0) * qfDz (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = secP1_ltanA_5 := by
  rcases toModSer5_coords .P1 with ⟨hx, hy, hz⟩
  have hxA : toModSer5 (PowerSeries.C (diskSpec .P3).x0) = ModSer5.ofConst (diskX5 .P3).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P3).1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P3).coeff0_coords.1] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  have hyA : toModSer5 (PowerSeries.C (diskSpec .P3).y0) = ModSer5.ofConst (diskY5 .P3).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P3).2.1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P3).coeff0_coords.2.1] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  have hzA : toModSer5 (PowerSeries.C (diskSpec .P3).z0) = ModSer5.ofConst (diskZ5 .P3).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P3).2.2
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P3).coeff0_coords.2.2] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  simp only [qfDx, qfDy, qfDz, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hxA, hyA, hzA, hx, hy, hz]; decide +kernel
private theorem secP1_cert :
    let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P3).x0) (PowerSeries.C (diskSpec .P3).y0) (PowerSeries.C (diskSpec .P3).z0) (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS
    ∃ (m0_1 m0_2 : ℤ_[7])
      (h0_1 : evalPS (7 * m0_1) (dvd_mul_right 7 m0_1) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P4) = 0)
      (h1_1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_1 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P4))) ≠ 0)
      (h0_2 : evalPS (7 * m0_2) (dvd_mul_right 7 m0_2) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P5) = 0)
      (h1_2 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_2 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P5))) ≠ 0),
      PadicInt.toZModPow 4 m0_1 = (0 : ZMod (7 ^ 4)) ∧
      PadicInt.toZModPow 4 m0_2 = (0 : ZMod (7 ^ 4)) ∧
      toModSer5 (henselRootPSFrom 1 LsecPS .P4 m0_1 h0_1 h1_1) = secP1_s5_1 ∧
      toModSer5 (henselRootPSFrom 1 LsecPS .P5 m0_2 h0_2 h1_2) = secP1_s5_2 ∧
      ∀ (m : ℤ_[7]),
        (qcHessPrim (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2 : ℚ_[7]) ≠ 0 →
        (qfDx (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2 : ℚ_[7]) ≠ 0 →
        let m1 := m0_1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P4 m0_1 h0_1 h1_1)
        let m2 := m0_2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P5 m0_2 h0_2 h1_2)
        let p := diskParam .P1 m
        let lsecP0m := (diskSpec .P3).y0 * p.2.2 - (diskSpec .P3).z0 * p.2.1
        let ltanAm := (diskSpec .P3).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P3).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P3).z0 * qfDz p.1 p.2.1 p.2.2
        PadicInt.toZMod lsecP0m ≠ 0 ∧ PadicInt.toZMod ltanAm ≠ 0 ∧
        PadicInt.toZModPow 5 lsecP0m = evalModSer5AtSevenMul secP1_lsecP0_5 (PadicInt.toZModPow 5 m) ∧
        PadicInt.toZModPow 5 ltanAm = evalModSer5AtSevenMul secP1_ltanA_5 (PadicInt.toZModPow 5 m) ∧
        mod5To4 (PadicInt.toZModPow 5 m1) = mod5To4 (henselM5 0 secP1_s5_1 (PadicInt.toZModPow 5 m)) ∧
        mod5To4 (PadicInt.toZModPow 5 m2) = mod5To4 (henselM5 0 secP1_s5_2 (PadicInt.toZModPow 5 m)) ∧
        Disjoint (ptDiv0Q7 .P1 m).1.support (subD0Q7 2 (tanResDivQ7 .P1 m) (degDiv_tanResDivQ7 .P1 m)).1.support ∧
        h7LocQ7 (ptDiv0Q7 .P1 m) (subD0Q7 2 (tanResDivQ7 .P1 m) (degDiv_tanResDivQ7 .P1 m)) =
          log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) / (ltanAm : ℚ_[7]) ^ 2) /
                (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (lsecP0m : ℚ_[7]) ^ 2)) +
          2 * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P3) +
          2 * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P4) + 2 * h7LocQ7 (ptDiv0Q7 .P1 m) ⟨tinyDiv [(.P4, m1, 0)], degDiv_tinyDiv _⟩ +
          2 * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P5) + 2 * h7LocQ7 (ptDiv0Q7 .P1 m) ⟨tinyDiv [(.P5, m2, 0)], degDiv_tinyDiv _⟩ +
          h7LocQ7 (ptDiv0Q7 .P1 m) baseOffsetQ7 :=
  secant_tanRes_cert .P1 .P3 .P4 .P5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    secP1_Lsec5 secP1_hLsec5 secP1_lsecP0_5 secP1_ltanA_5 secP1_hlsecP0 secP1_hltanA
    (by decide) (by decide) (by dsimp only [diskSpec]; decide +kernel)
    0 0 secP1_s5_1 secP1_s5_2 rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def zrB_P1_F : Stage2.V 3 ℤ := mkV3 0 0 1 0 (-1) (-1) 0 0 0 1
private def zrB_P1_pw0 : Fin 3 → ℚ := ![((-7 : ℚ) / 113), ((47 : ℚ) / 113), ((-115 : ℚ) / 113)]
private def zrB_P1_qv0 : Fin 3 → ℚ := ![((16 : ℚ) / 113), ((-86 : ℚ) / 113), ((132 : ℚ) / 113)]
private def zrB_P1_vA0 : Fin 3 → ℚ := ![((-2 : ℚ) / 37), ((71 : ℚ) / 37), ((-113 : ℚ) / 37)]
private lemma zrB_P1_divHom (E0 : Stage2.Div ℚ_[7])
    (hE0 : IsChowWDiv 3 E0 (t2DenW (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2))
    (hFQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrB_P1_F) ≠ 0) :
    Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrB_P1_F)) hFQ =
      E0 + ([(.P0, 2), (.P1, 3), (.P2, 3), (.P4, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum := by
  rcases toTruncSerQ7_t2PwQv_mul .P1 0 (TruncSerQ.trunc (by decide : 1 ≤ 6) wQ6_P1) (TruncSerQ.trunc (by decide : 1 ≤ 6) 1) (TruncSerQ.trunc (by decide : 1 ≤ 6) (TruncSerQ.lin 6 0)) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.2.2⟩ (![⟨![((-7 : ℚ) / 113)]⟩, ⟨![((47 : ℚ) / 113)]⟩, ⟨![((-115 : ℚ) / 113)]⟩]) (![⟨![((16 : ℚ) / 113)]⟩, ⟨![((-86 : ℚ) / 113)]⟩, ⟨![((132 : ℚ) / 113)]⟩]) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t2DenW, t2E1w, t2E2w, t2E3w, t2E1yw, t2E2yw, t2E3yw, qcT2M11w, qcT2M12w, qcT2M21w]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel) with ⟨hPw1, hQv1⟩
  have hspec := t2_chow_poly_spec .P1 0 0
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT2ChowW (-t) 1 c (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := hspec; ⟨P, hP⟩
  have hcp :
      ∃ chowP : Polynomial (Polynomial ℚ_[7]),
        (∀ t c : ℚ_[7], qcT2ChowW (-t) 1 c (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2 = (chowP.eval (Polynomial.C c)).eval t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ 3) * (qcT2ChowW (-t) 1 (0 : ℚ_[7]) (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2 / t2DenW (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2) = evalMonic (fun i => (zrB_P1_pw0 i : ℚ_[7])) t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (3 - 1)) * ((Polynomial.derivative chowP).eval (Polynomial.C (0 : ℚ_[7]))).eval t / t2DenW (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2 = evalQuot (fun i => (zrB_P1_qv0 i : ℚ_[7])) t) := by
    rcases hspec with ⟨P, h1, h2, h3⟩
    have hevP : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t2PwPS .P1 0 i) : ℚ_[7]) = (zrB_P1_pw0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hPw1 i)).trans (by change ((((![⟨![((-7 : ℚ) / 113)]⟩, ⟨![((47 : ℚ) / 113)]⟩, ⟨![((-115 : ℚ) / 113)]⟩] : Fin 3 → TruncSerQ 1) i).coeff ⟨0, by omega⟩ : ℚ) : ℚ_[7]) = _; congr 1; fin_cases i <;> decide +kernel)
    have hevQ : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t2QvPS .P1 0 i) : ℚ_[7]) = (zrB_P1_qv0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hQv1 i)).trans (by change ((((![⟨![((16 : ℚ) / 113)]⟩, ⟨![((-86 : ℚ) / 113)]⟩, ⟨![((132 : ℚ) / 113)]⟩] : Fin 3 → TruncSerQ 1) i).coeff ⟨0, by omega⟩ : ℚ) : ℚ_[7]) = _; congr 1; fin_cases i <;> decide +kernel)
    exact ⟨P, h1, fun t => (h2 t).trans (by congr 1; funext i; exact hevP i), fun t => (h3 t).trans (by congr 1; funext i; exact hevQ i)⟩
  refine divHom_zeroRes_v3_eq (by omega) 0 E0 _ _ hE0 zrB_P1_pw0 zrB_P1_qv0 zrB_P1_vA0 hcp
    (by decide +kernel) (by funext i; fin_cases i <;> decide +kernel) zrB_P1_F hFQ
    (by dsimp only; funext i; fin_cases i <;> decide +kernel) [(.P0, 2), (.P1, 3), (.P2, 3), (.P4, 1)] (by decide) (by decide) (by decide) ?_
  intro bk hbk
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P0 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P0 0 (1 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P1 .P0 0 0 1 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P0 2 (by omega) (TruncSerQ.trunc (by decide : 2 ≤ 9) 1) (TruncSerQ.trunc (by decide : 2 ≤ 9) (TruncSerQ.lin 9 0)) (TruncSerQ.trunc (by decide : 2 ≤ 9) wQ9_P0) ⟨toTruncSerQ7_trunc (by decide : 2 ≤ 9) _ _ toTruncSerQ7_P0_9.1, toTruncSerQ7_trunc (by decide : 2 ≤ 9) _ _ toTruncSerQ7_P0_9.2.1, toTruncSerQ7_trunc (by decide : 2 ≤ 9) _ _ toTruncSerQ7_P0_9.2.2⟩ zrB_P1_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P0 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P1 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P1 .P1 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P1 3 (by omega) (TruncSerQ.trunc (by decide : 3 ≤ 6) wQ6_P1) (TruncSerQ.trunc (by decide : 3 ≤ 6) 1) (TruncSerQ.trunc (by decide : 3 ≤ 6) (TruncSerQ.lin 6 0)) ⟨toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P1_6.1, toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P1_6.2.1, toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P1_6.2.2⟩ zrB_P1_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P1 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P2 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P1 .P2 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P2 3 (by omega) (TruncSerQ.trunc (by decide : 3 ≤ 6) 1) (TruncSerQ.trunc (by decide : 3 ≤ 6) (TruncSerQ.lin 6 1)) (TruncSerQ.trunc (by decide : 3 ≤ 6) wQ6_P2) ⟨toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.1, toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1, toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2⟩ zrB_P1_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P2 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_singleton.mp hbk with rfl
  have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P4 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P4 0 (0 : ℚ_[7]) (by simpa using t2ChowW_pt_ne_zero_of_mod7 .P1 .P4 0 0 0 (by decide +kernel)))
  have hord := pt_le_divHom_truncN_d .P4 1 (by omega) (TruncSerQ.trunc (by decide : 1 ≤ 5) 1) (TruncSerQ.trunc (by decide : 1 ≤ 5) (TruncSerQ.lin 5 1)) (TruncSerQ.trunc (by decide : 1 ≤ 5) wQ5_P4) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 5) _ _ toTruncSerQ7_P4_5.1, toTruncSerQ7_trunc (by decide : 1 ≤ 5) _ _ toTruncSerQ7_P4_5.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 5) _ _ toTruncSerQ7_P4_5.2.2⟩ zrB_P1_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P4 0))
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
  dsimp only; rw [hE0_0, zero_add]; exact hord
private def zrA_P1_F : Stage2.V 3 ℤ := mkV3 1 (-3) (-2) 2 3 1 0 0 2 0
private def zrA_P1_pw0 : Fin 4 → ℚ := ![((4 : ℚ) / 565), ((-11 : ℚ) / 113), ((282 : ℚ) / 565), ((-646 : ℚ) / 565)]
private def zrA_P1_qv0 : Fin 4 → ℚ := ![((-9 : ℚ) / 226), ((213 : ℚ) / 565), ((-138 : ℚ) / 113), ((1551 : ℚ) / 1130)]
private def zrA_P1_vA0 : Fin 4 → ℚ := ![((167 : ℚ) / 10), ((-753 : ℚ) / 5), ((2342 : ℚ) / 5), ((-1017 : ℚ) / 2)]
private lemma zrA_P1_divHom (E0 : Stage2.Div ℚ_[7])
    (hE0 : IsChowWDiv 4 E0 (qcT3DenW (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2))
    (hFQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P1_F) ≠ 0) :
    Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P1_F)) hFQ =
      E0 + ([(.P1, 3), (.P2, 3), (.P3, 1), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum := by
  rcases toTruncSerQ7_t3PwQv_mul .P1 0 (TruncSerQ.trunc (by decide : 1 ≤ 6) wQ6_P1) (TruncSerQ.trunc (by decide : 1 ≤ 6) 1) (TruncSerQ.trunc (by decide : 1 ≤ 6) (TruncSerQ.lin 6 0)) (![⟨![1]⟩, ⟨![((1551 : ℚ) / 1130)]⟩, ⟨![((252 : ℚ) / 565)]⟩, ⟨![((33 : ℚ) / 565)]⟩, ⟨![((3 : ℚ) / 1130)]⟩, ⟨![((646 : ℚ) / 565)]⟩, ⟨![((138 : ℚ) / 113)]⟩, ⟨![((57 : ℚ) / 226)]⟩, ⟨![((9 : ℚ) / 565)]⟩, ⟨![((282 : ℚ) / 565)]⟩, ⟨![((213 : ℚ) / 565)]⟩, ⟨![((21 : ℚ) / 565)]⟩, ⟨![((11 : ℚ) / 113)]⟩, ⟨![((9 : ℚ) / 226)]⟩, ⟨![((4 : ℚ) / 565)]⟩]) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 6) _ _ toTruncSerQ7_P1_6.2.2⟩ (by intro k; fin_cases k <;> (dsimp only [qcEvalDeg5]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel)) (![⟨![((4 : ℚ) / 565)]⟩, ⟨![((-11 : ℚ) / 113)]⟩, ⟨![((282 : ℚ) / 565)]⟩, ⟨![((-646 : ℚ) / 565)]⟩]) (![⟨![((-9 : ℚ) / 226)]⟩, ⟨![((213 : ℚ) / 565)]⟩, ⟨![((-138 : ℚ) / 113)]⟩, ⟨![((1551 : ℚ) / 1130)]⟩]) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel) (fun i => match i with | 0 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 1 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 2 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp only [truncSerQ_ofNat, truncSerQ_intCast]; apply truncSerQ_eq_of_coeff; decide +kernel | 3 => by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; apply truncSerQ_eq_of_coeff; decide +kernel) with ⟨hPw1, hQv1⟩
  have hspec := t3_chow_poly_spec .P1 0 0
  have hpoly : ∃ chowP : Polynomial (Polynomial ℚ_[7]), ∀ t c : ℚ_[7],
      qcT3ChowW (-t) 1 c (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2 = (chowP.eval (Polynomial.C c)).eval t :=
    let ⟨P, hP, _, _⟩ := hspec; ⟨P, hP⟩
  have hcp :
      ∃ chowP : Polynomial (Polynomial ℚ_[7]),
        (∀ t c : ℚ_[7], qcT3ChowW (-t) 1 c (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2 = (chowP.eval (Polynomial.C c)).eval t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ 4) * (qcT3ChowW (-t) 1 (0 : ℚ_[7]) (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2 / qcT3DenW (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2) = evalMonic (fun i => (zrA_P1_pw0 i : ℚ_[7])) t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (4 - 1)) * ((Polynomial.derivative chowP).eval (Polynomial.C (0 : ℚ_[7]))).eval t / qcT3DenW (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2 = evalQuot (fun i => (zrA_P1_qv0 i : ℚ_[7])) t) := by
    rcases hspec with ⟨P, h1, h2, h3⟩
    have hevP : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t3PwPS .P1 0 i) : ℚ_[7]) = (zrA_P1_pw0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hPw1 i)).trans (by change ((((![⟨![((4 : ℚ) / 565)]⟩, ⟨![((-11 : ℚ) / 113)]⟩, ⟨![((282 : ℚ) / 565)]⟩, ⟨![((-646 : ℚ) / 565)]⟩] : Fin 4 → TruncSerQ 1) i).coeff ⟨0, by omega⟩ : ℚ) : ℚ_[7]) = _; congr 1; fin_cases i <;> decide +kernel)
    have hevQ : ∀ i, (evalPS (7 * 0) (dvd_mul_right 7 0) (t3QvPS .P1 0 i) : ℚ_[7]) = (zrA_P1_qv0 i : ℚ_[7]) := fun i => by
      change ((evalPSFun (7 * 0) _ : ℤ_[7]) : ℚ_[7]) = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrArg (fun s : TruncSerQ7 1 => s.coeff ⟨0, by omega⟩) (hQv1 i)).trans (by change ((((![⟨![((-9 : ℚ) / 226)]⟩, ⟨![((213 : ℚ) / 565)]⟩, ⟨![((-138 : ℚ) / 113)]⟩, ⟨![((1551 : ℚ) / 1130)]⟩] : Fin 4 → TruncSerQ 1) i).coeff ⟨0, by omega⟩ : ℚ) : ℚ_[7]) = _; congr 1; fin_cases i <;> decide +kernel)
    exact ⟨P, h1, fun t => (h2 t).trans (by congr 1; funext i; exact hevP i), fun t => (h3 t).trans (by congr 1; funext i; exact hevQ i)⟩
  refine divHom_zeroRes_v3_eq (by omega) 0 E0 _ _ hE0 zrA_P1_pw0 zrA_P1_qv0 zrA_P1_vA0 hcp
    (by decide +kernel) (by funext i; fin_cases i <;> decide +kernel) zrA_P1_F hFQ
    (by dsimp only; funext i; fin_cases i <;> decide +kernel) [(.P1, 3), (.P2, 3), (.P3, 1), (.P5, 1)] (by decide) (by decide) (by decide) ?_
  intro bk hbk
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P1 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P1 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P1 .P1 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P1 3 (by omega) (TruncSerQ.trunc (by decide : 3 ≤ 6) wQ6_P1) (TruncSerQ.trunc (by decide : 3 ≤ 6) 1) (TruncSerQ.trunc (by decide : 3 ≤ 6) (TruncSerQ.lin 6 0)) ⟨toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P1_6.1, toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P1_6.2.1, toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P1_6.2.2⟩ zrA_P1_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P1 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P2 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P2 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P1 .P2 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P2 3 (by omega) (TruncSerQ.trunc (by decide : 3 ≤ 6) 1) (TruncSerQ.trunc (by decide : 3 ≤ 6) (TruncSerQ.lin 6 1)) (TruncSerQ.trunc (by decide : 3 ≤ 6) wQ6_P2) ⟨toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.1, toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.2.1, toTruncSerQ7_trunc (by decide : 3 ≤ 6) _ _ toTruncSerQ7_P2_6.2.2⟩ zrA_P1_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P2 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_cons.mp hbk with rfl | hbk
  · have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P3 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P3 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P1 .P3 0 0 0 (by decide +kernel)))
    have hord := pt_le_divHom_truncN_d .P3 1 (by omega) (TruncSerQ.trunc (by decide : 1 ≤ 3) 1) (TruncSerQ.trunc (by decide : 1 ≤ 3) (TruncSerQ.lin 3 0)) (TruncSerQ.trunc (by decide : 1 ≤ 3) wQ3_P3) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P3_3.2.2⟩ zrA_P1_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P3 0))
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
    dsimp only; rw [hE0_0, zero_add]; exact hord
  rcases List.mem_singleton.mp hbk with rfl
  have hE0_0 : E0 (Stage2.ptPlace (diskParamPt .P5 0)) = 0 := Finsupp.notMem_support_iff.mp (hE0.notMem_support_ptPlace_of_chowW_ne_zero hpoly .P5 0 (0 : ℚ_[7]) (by simpa using t3ChowW_pt_ne_zero_of_mod7 .P1 .P5 0 0 0 (by decide +kernel)))
  have hord := pt_le_divHom_truncN_d .P5 1 (by omega) (TruncSerQ.trunc (by decide : 1 ≤ 3) 1) (TruncSerQ.trunc (by decide : 1 ≤ 3) (TruncSerQ.lin 3 (-1))) (TruncSerQ.trunc (by decide : 1 ≤ 3) wQ3_P5) ⟨toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P5_3.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P5_3.2.1, toTruncSerQ7_trunc (by decide : 1 ≤ 3) _ _ toTruncSerQ7_P5_3.2.2⟩ zrA_P1_F hFQ (by intro j hj; dsimp only [Stage2.evalV, Stage2.mapV]; simp only [eq_intCast, truncSerQ_intCast]; clear * - j hj; revert j hj; decide +kernel) (Stage2.ptPlace (diskParamPt .P5 0))
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hord
  dsimp only; rw [hE0_0, zero_add]; exact hord
private def p1_g5_Q6 : TruncSerQ 6 := ⟨![0, 0, 0, 0, 0, (-3 : ℚ)]⟩
private def p1_g5_M7 : ModSerN 7 := ⟨![0, 0, 0, 0, 0, 16804, 16795]⟩
private def p1_f4_Q5 : TruncSerQ 5 := ⟨![0, 0, 0, 0, 2]⟩
private def p1_f4_M7 : ModSerN 7 := ⟨![0, 0, 0, 0, 2, 16801, 16796]⟩
private def p1_z_Q2 : TruncSerQ 2 := ⟨![0, 1]⟩
private def p1_z_M5 : ModSerN 5 := ⟨![0, 1, 0, 0, 0]⟩
private def p1_xmz_Q2 : TruncSerQ 2 := ⟨![0, (-1 : ℚ)]⟩
private def p1_xmz_M5 : ModSerN 5 := ⟨![0, 16806, 16806, 3, 2]⟩
private def p1_xmyz_5 : ModSer5 := ⟨16806, 16806, 16806, 3, 2⟩
private def p1_l1_5 : ModSer5 := ⟨1, 1, 16806, 3, 2⟩
private def p1_l0_5 : ModSer5 := ⟨1, 3, 0, 0, 0⟩
private def p1_f2Q_5 : ModSer5 := ⟨135, 180, 2478, 14187, 15801⟩
private def p1_f2P0_5 : ModSer5 := ⟨45, 13923, 13943, 8672, 6255⟩
private def p1_f3Q_5 : ModSer5 := ⟨3953, 11047, 10689, 14417, 11039⟩
private def p1_f3P0_5 : ModSer5 := ⟨8898, 13492, 6876, 2006, 15654⟩
private def p1_pU1_2 : ModSerN 2 := ⟨![6299, 12073]⟩
private def p1_qU1_2 : ModSerN 2 := ⟨![10254, 11952]⟩
private def p1_pU2_2 : ModSerN 2 := ⟨![9815, 15358]⟩
private def p1_qU2_2 : ModSerN 2 := ⟨![2823, 3166]⟩

private def p1Base49 (B : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (h7BaseDiv0BaseAlt5 B .P1) + h7TinyBaseAlt49 B .P1 y

private def p1Tiny49 (B : Disk11) (mB49 : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  h7TinyBaseAlt49 .P1 B mB49 - h7TinyBaseAlt49 .P0 B mB49

private def p1Off49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (h7BaseDiv0BaseOffset5 .P1) + h7TinyBaseOffset49 .P1 y

private def p1W49 (k : Fin 3) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  mod5To49 (baseHeightW5 .P1 k) + h7TinyW49 k .P1 y

-- H1 on P1:
--   -3*T2: +6*off - 3*W0 + 3*(P4+P5+P6) + 3*(P3 + tiny(P3) + V0 + tiny(V0) + V3 + tiny(V3))
--   +tanRes: +2*P3 + 2*P4 + 2*tiny_sec(P4) + 2*P5 + 2*tiny_sec(P5) + off
--   -3*P1_move: +3*(P3 + P4 + P5 + off)
--   -3*P4: -3*P4
--   Totals: off: +10, W0: -3, P3: +8, P4: +5, P5: +8, P6: +3, V0: +3, V3: +3
private def p1H1_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  -globalQ1Disk49 .P1 y +
  log7Mod49 ((mod5To49 (p1_pU1_2.coeff 0) + 7 * mod5To49 (p1_pU1_2.coeff 1) * y) *
    (mod5To49 (p1_qU1_2.coeff 0) + 7 * mod5To49 (p1_qU1_2.coeff 1) * y)⁻¹) +
  10 * p1Off49 y - 3 * p1W49 0 y +
  8 * p1Base49 .P3 y + 5 * p1Base49 .P4 y + 8 * p1Base49 .P5 y + 3 * p1Base49 .P6 y +
  3 * p1Base49 .V0 y + 3 * p1Base49 .V3 y +
  3 * (p1Tiny49 .P3 (henselM49 (t2P1_m4 0) (t2P1_s5 0) y) +
       p1Tiny49 .V0 (henselM49 (t2P1_m4 1) (t2P1_s5 1) y) +
       p1Tiny49 .V3 (henselM49 (t2P1_m4 2) (t2P1_s5 2) y)) +
  2 * (p1Tiny49 .P4 (henselM49 0 secP1_s5_1 y) + p1Tiny49 .P5 (henselM49 0 secP1_s5_2 y))

-- H2 on P1:
--   -T3: +2*off - W0 + 2*P4 + (P2 + tiny3(P2) + V0 + tiny3(V0) + V1 + tiny3(V1))
--   +T2: -2*off + W0 - (P4+P5+P6) - (P3 + tiny2(P3) + V0 + tiny2(V0) + V3 + tiny2(V3))
--   +P1_move: -(P3 + P4 + P5 + off)
--   -2*P2 + 2*P4
--   Totals: off: -1, W0: 0, P2: -1, P3: -2, P4: +2, P5: -2, P6: -1, V0: 0, V1: +1, V3: -1
private def p1H2_49 (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  -globalQ2Disk49 .P1 y +
  log7Mod49 ((mod5To49 (p1_pU2_2.coeff 0) + 7 * mod5To49 (p1_pU2_2.coeff 1) * y) *
    (mod5To49 (p1_qU2_2.coeff 0) + 7 * mod5To49 (p1_qU2_2.coeff 1) * y)⁻¹) -
  p1Off49 y - p1Base49 .P2 y - 2 * p1Base49 .P3 y + 2 * p1Base49 .P4 y -
  2 * p1Base49 .P5 y - p1Base49 .P6 y + p1Base49 .V1 y - p1Base49 .V3 y +
  (p1Tiny49 .P2 (henselM49 (t3P1_m4 0) (t3P1_s5 0) y) +
   p1Tiny49 .V0 (henselM49 (t3P1_m4 1) (t3P1_s5 1) y) +
   p1Tiny49 .V1 (henselM49 (t3P1_m4 2) (t3P1_s5 2) y)) -
  (p1Tiny49 .P3 (henselM49 (t2P1_m4 0) (t2P1_s5 0) y) +
   p1Tiny49 .V0 (henselM49 (t2P1_m4 1) (t2P1_s5 1) y) +
   p1Tiny49 .V3 (henselM49 (t2P1_m4 2) (t2P1_s5 2) y))

private lemma p1_uniq_mod49 (y : ZMod (7 ^ 2)) (h : p1H1_49 y = 0 ∧ 4 * p1H2_49 y = 0) : mod49To7 y = 0 := by
  revert y h; decide +kernel

private lemma p1_g1_mod49 : 4 * p1H2_49 1 - 4 * p1H2_49 (-1) = 7 * (2 * (5 : ZMod (7 ^ 2))) := by
  decide +kernel


private lemma p1_uConst_lead
    (h30 : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P1_fA0Q ≠ 0)
    (h20 : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P1_fA0Q ≠ 0)
    (hA : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P1_F) ≠ 0)
    (hB : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P1_F) ≠ 0)
    (hL1 : Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (1 : ℚ) 1 1) ≠ 0)
    (hZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 ≠ 0)
    (hY2 : Stage2.mapV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 ≠ 0)
    (hXmZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0) :
    let u :=
      (Stage2.toFuncFieldUnit 3 _ h30) ^ (4 : ℤ) *
      (Stage2.toFuncFieldUnit 3 _ hA) ^ (-4 : ℤ) *
      (Stage2.toFuncFieldUnit 3 _ hB) ^ (4 : ℤ) *
      (Stage2.toFuncFieldUnit 3 _ h20) ^ (-4 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hL1) ^ (4 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hZ) ^ (-1 : ℤ) *
      (Stage2.toFuncFieldUnit 2 _ hY2) ^ (-2 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hXmZ) ^ (1 : ℤ)
    Disjoint (Stage2.divFuncRaw u).support (baseDiv0Q7 .P1).1.support ∧
    h7LocQ7 (baseDiv0Q7 .P1) (Stage2.divFunc u) = log7 (-16 : ℚ_[7]) := by
  intro u
  have lQ0 := (hasLeadAt_of_truncQ (N := 5) (k := 3) .P1 wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 1 (by omega) 1 (by norm_num) (by decide) (by decide) t3P1_fA0Q h30 0 (by omega) (((-27 : ℚ) / 17)) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (4 : ℤ)
  have lQ1 := (hasLeadAt_of_truncQ (N := 5) (k := 3) .P1 wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 1 (by omega) 1 (by norm_num) (by decide) (by decide) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P1_F) hA 3 (by omega) (3) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (-4 : ℤ)
  have lQ2 := (hasLeadAt_of_truncQ (N := 5) (k := 3) .P1 wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 1 (by omega) 1 (by norm_num) (by decide) (by decide) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P1_F) hB 3 (by omega) (2) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (4 : ℤ)
  have lQ3 := (hasLeadAt_of_truncQ (N := 5) (k := 3) .P1 wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 1 (by omega) 1 (by norm_num) (by decide) (by decide) t2P1_fA0Q h20 0 (by omega) (135) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (-4 : ℤ)
  have lQ4 := (hasLeadAt_of_truncQ (N := 5) (k := 1) .P1 wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 1 (by omega) 1 (by norm_num) (by decide) (by decide) (Stage2.linFormV1 (1 : ℚ) 1 1) hL1 0 (by omega) (1) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (4 : ℤ)
  have lQ5 := (hasLeadAt_of_truncQ (N := 5) (k := 1) .P1 wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 1 (by omega) 1 (by norm_num) (by decide) (by decide) certLineZ_V1 hZ 1 (by omega) (1) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (-1 : ℤ)
  have lQ6 := (hasLeadAt_of_truncQ (N := 5) (k := 2) .P1 wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 1 (by omega) 1 (by norm_num) (by decide) (by decide) certConicY2mXZ_V2 hY2 0 (by omega) (1) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (-2 : ℤ)
  have lQ7 := (hasLeadAt_of_truncQ (N := 5) (k := 1) .P1 wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 1 (by omega) 1 (by norm_num) (by decide) (by decide) certLineXmZ_V1 hXmZ 1 (by omega) ((-1 : ℚ)) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (1 : ℤ)
  have l00 := (hasLeadAt_of_truncQ (N := 4) (k := 3) .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by omega) 1 (by norm_num) (by decide) (by decide) t3P1_fA0Q h30 0 (by omega) (((3 : ℚ) / 17)) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (4 : ℤ)
  have l01 := (hasLeadAt_of_truncQ (N := 4) (k := 3) .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by omega) 1 (by norm_num) (by decide) (by decide) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P1_F) hA 0 (by omega) (1) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (-4 : ℤ)
  have l02 := (hasLeadAt_of_truncQ (N := 4) (k := 3) .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by omega) 1 (by norm_num) (by decide) (by decide) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P1_F) hB 2 (by omega) (1) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (4 : ℤ)
  have l03 := (hasLeadAt_of_truncQ (N := 4) (k := 3) .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by omega) 1 (by norm_num) (by decide) (by decide) t2P1_fA0Q h20 0 (by omega) (45) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (-4 : ℤ)
  have l04 := (hasLeadAt_of_truncQ (N := 4) (k := 1) .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by omega) 1 (by norm_num) (by decide) (by decide) (Stage2.linFormV1 (1 : ℚ) 1 1) hL1 0 (by omega) (1) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (4 : ℤ)
  have l05 := (hasLeadAt_of_truncQ (N := 4) (k := 1) .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by omega) 1 (by norm_num) (by decide) (by decide) certLineZ_V1 hZ 2 (by omega) (1) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (-1 : ℤ)
  have l06 := (hasLeadAt_of_truncQ (N := 4) (k := 2) .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by omega) 1 (by norm_num) (by decide) (by decide) certConicY2mXZ_V2 hY2 3 (by omega) (1) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (-2 : ℤ)
  have l07 := (hasLeadAt_of_truncQ (N := 4) (k := 1) .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by omega) 1 (by norm_num) (by decide) (by decide) certLineXmZ_V1 hXmZ 0 (by omega) (1) (by norm_num) (by decide +kernel) (by decide +kernel)).zpow (1 : ℤ)
  have hLQ : HasLeadAt .P1 u 0 (((-16 : ℚ) / 4228250625) : ℚ_[7]) := by
    convert ((((((lQ0.mul lQ1).mul lQ2).mul lQ3).mul lQ4).mul lQ5).mul lQ6).mul lQ7 using 1 <;> norm_num
  have hL0 : HasLeadAt .P0 u 0 (((1 : ℚ) / 4228250625) : ℚ_[7]) := by
    convert ((((((l00.mul l01).mul l02).mul l03).mul l04).mul l05).mul l06).mul l07 using 1 <;> norm_num
  have h := h7LocQ7_baseDiv0_divFunc_of_hasLeadAt .P1 u _ _ hLQ hL0
  rw [show (((-16 : ℚ) / 4228250625) : ℚ_[7]) / (((1 : ℚ) / 4228250625) : ℚ_[7]) = (-16 : ℚ_[7]) by norm_num] at h
  exact h

private lemma p1_g5_Q6_eq : toTruncSerQ7Hom 6 (qcG5Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = truncSerQToQ7 6 p1_g5_Q6 := by
  have h : toTruncSerQ7Hom 6 (qcG5Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) =
      truncSerQToQ7 6 (qcG5Prim wQ6_P1 1 (TruncSerQ.lin 6 0)) := by
    simp only [qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      toTruncSerQ7_P1_6.1, toTruncSerQ7_P1_6.2.1, toTruncSerQ7_P1_6.2.2]
  rw [h]; congr 1; dsimp only [qcG5Prim]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p1_g5_M7_eq : toModSerN 7 (qcG5Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = p1_g5_M7 := by
  simp only [qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
    toModSerN7_coords_P1.1, toModSerN7_coords_P1.2.1, toModSerN7_coords_P1.2.2]
  simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel

private lemma p1_f4_Q5_eq : toTruncSerQ7Hom 5 (qcF4Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = truncSerQToQ7 5 p1_f4_Q5 := by
  have h : toTruncSerQ7Hom 5 (qcF4Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) =
      truncSerQToQ7 5 (qcF4Prim wQ5_P1 1 (TruncSerQ.lin 5 0)) := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat,
      toTruncSerQ7_P1_5.1, toTruncSerQ7_P1_5.2.1, toTruncSerQ7_P1_5.2.2]
  rw [h]; congr 1; dsimp only [qcF4Prim]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p1_f4_M7_eq : toModSerN 7 (qcF4Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = p1_f4_M7 := by
  simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat,
    toModSerN7_coords_P1.1, toModSerN7_coords_P1.2.1, toModSerN7_coords_P1.2.2]
  simp only [modSerN_ofNat]; apply modSerN_eq_of_coeff; decide +kernel

private lemma p1_z_Q2_eq : toTruncSerQ7Hom 2 (diskSpec .P1).zPS = truncSerQToQ7 2 p1_z_Q2 := by
  rw [toTruncSerQ7_trunc (by omega : 2 ≤ 5) _ _ toTruncSerQ7_P1_5.2.2]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p1_z_M5_eq : toModSerN 5 (diskSpec .P1).zPS = p1_z_M5 := by
  rw [toModSerN5_of_toModSer5 (toModSer5_coords .P1).2.2]; apply modSerN_eq_of_coeff; decide +kernel

private lemma p1_xmz_Q2_eq : toTruncSerQ7Hom 2 ((diskSpec .P1).xPS - (diskSpec .P1).zPS) = truncSerQToQ7 2 p1_xmz_Q2 := by
  have h : toTruncSerQ7Hom 2 ((diskSpec .P1).xPS - (diskSpec .P1).zPS) =
      truncSerQToQ7 2 (TruncSerQ.trunc (by omega : 2 ≤ 5) wQ5_P1 - TruncSerQ.trunc (by omega : 2 ≤ 5) (TruncSerQ.lin 5 0)) := by
    simp only [map_sub, toTruncSerQ7_trunc (by omega : 2 ≤ 5) _ _ toTruncSerQ7_P1_5.1,
      toTruncSerQ7_trunc (by omega : 2 ≤ 5) _ _ toTruncSerQ7_P1_5.2.2]
  rw [h]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p1_xmz_M5_eq : toModSerN 5 ((diskSpec .P1).xPS - (diskSpec .P1).zPS) = p1_xmz_M5 := by
  rcases toModSer5_coords .P1 with ⟨hx5, _, hz5⟩
  have h5 : toModSer5 ((diskSpec .P1).xPS - (diskSpec .P1).zPS) = diskX5 .P1 - diskZ5 .P1 := by simp [hx5, hz5]
  rw [toModSerN5_of_toModSer5 h5]; apply modSerN_eq_of_coeff; decide +kernel

-- Separate H1 mod 49 lemma for P1!
private lemma p1_H1_zero (m : ℤ_[7]) (hm : m ≠ 0) (T2_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2))
    (hHess : qcHessPrim (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2 ≠ 0)
    (hDx : qfDx (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2 ≠ 0)
    (h1 : qcH1 .P1 m T2_div hT2.deg = 0) :
    p1H1_49 (mod5To49 (PadicInt.toZModPow 5 m)) = 0 := by
  rcases t2P1_cert with ⟨vA2, hM2, m0_2, h0_2, h1_2, hfA2_5, hm4_2, hs5_2, _, _, hT2_all⟩
  rcases secP1_cert with ⟨m0_s1, m0_s2, h0_s1, h1_s1, h0_s2, h1_s2, hm4_s1, hm4_s2, hs5_s1, hs5_s2, hsec_all⟩
  let fA2 := chowMovingF 0 (t2PwPS .P1 0) vA2 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P1_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P1_b s)) hM2
  rcases toModSer5_coords .P1 with ⟨hx5, hy5, hz5⟩
  have hf2Q_5 : toModSer5 (Stage2.evalV 3 fA2 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = p1_f2Q_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P1_fA5 from funext hfA2_5, hx5, hy5, hz5]; decide +kernel
  have hf2P0_5 : toModSer5 (Stage2.evalV 3 fA2 1 0 0) = p1_f2P0_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P1_fA5 from funext hfA2_5, map_one, map_zero]; decide +kernel
  have hL0_5 : toModSer5 (lineL0 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = p1_l0_5 := by
    simp only [lineL0, map_add, map_mul, map_ofNat, hy5, hz5]; decide +kernel
  rcases certify_divXPowPS_N (k := 4) (M := 3) (by omega) (by omega) _ p1_f4_Q5 p1_f4_Q5_eq (by decide) p1_f4_M7 p1_f4_M7_eq (by decide) with
    ⟨hf4_lt, hqF4_u, hqF4_M3, _, hf4_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p1_z_Q2 p1_z_Q2_eq (by decide) p1_z_M5 p1_z_M5_eq (by decide) with
    ⟨hz_lt, hqZ_u, hqZ_M4, _, hz_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p1_xmz_Q2 p1_xmz_Q2_eq (by decide) p1_xmz_M5 p1_xmz_M5_eq (by decide) with
    ⟨hxmz_lt, hqXmZ_u, hqXmZ_M4, _, hxmz_ev⟩
  let qF4 := divXPowPS 4 _ hf4_lt
  let qZ := divXPowPS 1 _ hz_lt
  let qXmZ := divXPowPS 1 _ hxmz_lt
  let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS
  let f2P0PS := Stage2.evalV 3 fA2 1 0 0
  let l0PS := lineL0 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS
  let lsecP0PS := PowerSeries.C (diskSpec .P3).y0 * (diskSpec .P1).zPS - PowerSeries.C (diskSpec .P3).z0 * (diskSpec .P1).yPS
  let ltanAPS := PowerSeries.C (diskSpec .P3).x0 * qfDx (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS +
    PowerSeries.C (diskSpec .P3).y0 * qfDy (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS +
    PowerSeries.C (diskSpec .P3).z0 * qfDz (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS
  let pU1 := f2P0PS ^ 3 * lsecP0PS ^ 2 * qF4 ^ 3 * l0PS ^ 13
  let qU1 := f2QPS ^ 3 * ltanAPS ^ 2 * qZ ^ 9 * qXmZ ^ 3
  have hpU1_M2 : toModSerN 2 pU1 = p1_pU1_2 := by
    dsimp only [pU1, f2P0PS, lsecP0PS, qF4, l0PS]
    simp only [map_mul, map_pow, toModSerN_trunc_occ (by omega : 2 ≤ 5) (toModSerN5_of_toModSer5 hf2P0_5),
      toModSerN_trunc_occ (by omega : 2 ≤ 5) (toModSerN5_of_toModSer5 secP1_hlsecP0),
      toModSerN_trunc_occ (by omega : 2 ≤ 3) hqF4_M3,
      toModSerN_trunc_occ (by omega : 2 ≤ 5) (toModSerN5_of_toModSer5 hL0_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU1_M2 : toModSerN 2 qU1 = p1_qU1_2 := by
    dsimp only [qU1, f2QPS, ltanAPS, qZ, qXmZ]
    simp only [map_mul, map_pow, toModSerN_trunc_occ (by omega : 2 ≤ 5) (toModSerN5_of_toModSer5 hf2Q_5),
      toModSerN_trunc_occ (by omega : 2 ≤ 5) (toModSerN5_of_toModSer5 secP1_hltanA),
      toModSerN_trunc_occ (by omega : 2 ≤ 4) hqZ_M4, toModSerN_trunc_occ (by omega : 2 ≤ 4) hqXmZ_M4]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU1_u : PadicInt.toZMod (PowerSeries.constantCoeff pU1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU1) = p1_pU1_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hpU1_M2
    rw [hc]; decide
  have hqU1_u : PadicInt.toZMod (PowerSeries.constantCoeff qU1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU1) = p1_qU1_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hqU1_M2
    rw [hc]; decide
  have hne_u : ∀ (p : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff p) ≠ 0 →
      (evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) ≠ 0 := fun p hp h0 =>
    hp (by rw [← toZMod_evalPS (dvd_mul_right 7 m) p, PadicInt.coe_eq_zero.mp h0, map_zero])
  have hf2Q_u : PadicInt.toZMod (PowerSeries.constantCoeff f2QPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2QPS).c0 ≠ 0; rw [hf2Q_5]; decide
  have hf2P0_u : PadicInt.toZMod (PowerSeries.constantCoeff f2P0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2P0PS).c0 ≠ 0; rw [hf2P0_5]; decide
  have hl0_u : PadicInt.toZMod (PowerSeries.constantCoeff l0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 l0PS).c0 ≠ 0; rw [hL0_5]; decide
  have hlsec_u : PadicInt.toZMod (PowerSeries.constantCoeff lsecP0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 lsecP0PS).c0 ≠ 0; rw [secP1_hlsecP0]; decide
  have hltan_u : PadicInt.toZMod (PowerSeries.constantCoeff ltanAPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 ltanAPS).c0 ≠ 0; rw [secP1_hltanA]; decide
  rcases hT2_all m hm T2_div hT2 (hne_u f2QPS hf2Q_u) (hne_u f2P0PS hf2P0_u) with ⟨_, hd_T2, hv_T2⟩
  rcases hsec_all m (PadicInt.coe_ne_zero.mpr hHess) (PadicInt.coe_ne_zero.mpr hDx) with ⟨_, _, _, _, _, _, hd_tan, hv_tan⟩
  rcases h7LocQ7_ptDiv0_baseAlt_P1_move m hm with ⟨hd_P1, hv_P1⟩
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .P1 .P4 (by decide) (by decide) m
  have hd_3T2 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_T2
  have hd_3P1 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P1
  have hd_3P4 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P4
  have hd_a := disjoint_support_sub hd_3T2 hd_tan
  have hd_b := disjoint_support_add hd_a hd_3P1
  have h1' := h1; unfold qcH1 at h1'
  rw [Eclean1Q7_eq, h7LocQ7_add_right hd_b hd_3P4, h7LocQ7_add_right hd_a hd_3P1,
    h7LocQ7_sub_right hd_3T2 hd_tan, h7LocQ7_zsmul_right 3 hd_T2, h7LocQ7_zsmul_right 3 hd_P1,
    h7LocQ7_zsmul_right 3 hd_P4, hv_T2, hv_tan, hv_P1] at h1'
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let p := diskParam .P1 m
  have hlog_comb :
      -3 * log7 (((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7])) +
      log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) /
        (((diskSpec .P3).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P3).y0 * qfDy p.1 p.2.1 p.2.2 +
          (diskSpec .P3).z0 * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2) /
        (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (((diskSpec .P3).y0 * p.2.2 - (diskSpec .P3).z0 * p.2.1 : ℤ_[7]) : ℚ_[7]) ^ 2)) -
      3 * log7 (((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7])) +
      log7 (qcPsi1Q7 .P1 m) =
      log7 ((ev pU1 : ℚ_[7]) / (ev qU1 : ℚ_[7])) := by
    have h7m_ne : ((7 * m : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
    have hl1_ne : ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P1 m
    have hf2Q_ne := hne_u f2QPS hf2Q_u; have hf2P0_ne := hne_u f2P0PS hf2P0_u
    have hl0_ne := hne_u l0PS hl0_u; have hlsec_ne := hne_u lsecP0PS hlsec_u; have hltan_ne := hne_u ltanAPS hltan_u
    have hqF4_ne := hne_u qF4 hqF4_u; have hqZ_ne := hne_u qZ hqZ_u; have hqXmZ_ne := hne_u qXmZ hqXmZ_u
    have hHess_ne : ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr hHess
    have hDx_ne : ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr hDx
    have hev_lsec : (diskSpec .P3).y0 * p.2.2 - (diskSpec .P3).z0 * p.2.1 = ev lsecP0PS := by simp only [ev, p, lsecP0PS, map_sub, map_mul, evalPS_C]; rfl
    have hev_ltan : (diskSpec .P3).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P3).y0 * qfDy p.1 p.2.1 p.2.2 +
        (diskSpec .P3).z0 * qfDz p.1 p.2.1 p.2.2 = ev ltanAPS := by
      simp only [ev, p, ltanAPS, qfDx, qfDy, qfDz, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, evalPS_C]; rfl
    have hev_xmz : p.1 - p.2.2 = ev ((diskSpec .P1).xPS - (diskSpec .P1).zPS) := by simp only [ev, p, map_sub]; rfl
    have hev_f4 : qcF4Prim p.1 p.2.1 p.2.2 = ev (qcF4Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) := by
      simp only [ev, p, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    have hev_l0 : lineL0 p.1 p.2.1 p.2.2 = ev l0PS := by simp only [ev, p, l0PS, lineL0, map_add, map_mul, map_ofNat]; rfl
    have hL1_coe : ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) = (p.1 : ℚ_[7]) + p.2.1 + p.2.2 := by simp
    have hPsi1N : ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (qcF4Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) : ℚ_[7]) ^ 3 *
        ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * (ev l0PS : ℚ_[7]) ^ 13 := by
      unfold qcPsi1Num; rw [hev_f4, hev_l0]; simp only [PadicInt.coe_mul, PadicInt.coe_pow]
    have hPsi1D : ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (diskSpec .P1).zPS : ℚ_[7]) ^ 9 * ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) *
        ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 13 := by
      unfold qcPsi1Den lineL1; simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_add]; rfl
    have hA_ne : ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf2Q_ne (pow_ne_zero 3 hl1_ne)) hf2P0_ne
    have hB_ne : ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) /
        (ev ltanAPS : ℚ_[7]) ^ 2) / (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (ev lsecP0PS : ℚ_[7]) ^ 2)) ≠ 0 :=
      div_ne_zero (div_ne_zero (mul_ne_zero hHess_ne (hL1_coe.symm ▸ hl1_ne)) (pow_ne_zero 2 hltan_ne)) (div_ne_zero hDx_ne (pow_ne_zero 2 hlsec_ne))
    have hC_ne : ((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := by
      rw [hev_xmz, show ev ((diskSpec .P1).xPS - (diskSpec .P1).zPS) = (7 * m) ^ 1 * ev qXmZ from hxmz_ev m, PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqXmZ_ne) (hL1_coe.symm ▸ hl1_ne)
    have hD_ne : qcPsi1Q7 .P1 m ≠ 0 := by
      unfold qcPsi1Q7; dsimp only; change ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0
      rw [hPsi1N, hPsi1D, show ev (qcF4Prim _ _ _) = (7 * m) ^ 4 * ev qF4 from hf4_ev m, show ev (diskSpec .P1).zPS = (7 * m) ^ 1 * ev qZ from hz_ev m]
      simp only [PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (pow_ne_zero 4 h7m_ne) hqF4_ne)) hDx_ne) (pow_ne_zero 13 hl0_ne))
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 9 (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqZ_ne)) hHess_ne) (pow_ne_zero 13 hl1_ne))
    rw [hev_lsec, hev_ltan]
    have hpow3 : ∀ (x : ℚ_[7]), x ≠ 0 → -3 * log7 x = log7 (x ^ (-3 : ℤ)) := fun x hx => by rw [log7_zpow hx (-3)]; norm_num
    rw [hpow3 _ hA_ne, sub_eq_add_neg, show -(3 * log7 _) = -3 * log7 _ by ring,
      hpow3 _ hC_ne, ← log7_mul (zpow_ne_zero (-3) hA_ne) hB_ne,
      ← log7_mul (mul_ne_zero (zpow_ne_zero (-3) hA_ne) hB_ne) (zpow_ne_zero (-3) hC_ne),
      ← log7_mul (mul_ne_zero (mul_ne_zero (zpow_ne_zero (-3) hA_ne) hB_ne) (zpow_ne_zero (-3) hC_ne)) hD_ne]
    congr 1; unfold qcPsi1Q7; dsimp only
    change ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3 / (ev f2P0PS : ℚ_[7])) ^ (-3 : ℤ) * _ * _ *
      (((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) = _
    rw [hPsi1N, hPsi1D, hev_xmz, show ev (qcF4Prim _ _ _) = (7 * m) ^ 4 * ev qF4 from hf4_ev m,
      show ev (diskSpec .P1).zPS = (7 * m) ^ 1 * ev qZ from hz_ev m,
      show ev ((diskSpec .P1).xPS - (diskSpec .P1).zPS) = (7 * m) ^ 1 * ev qXmZ from hxmz_ev m, hL1_coe]
    simp only [pU1, qU1, map_mul, map_pow, PadicInt.coe_mul, PadicInt.coe_pow]
    exact (by
      intro v7m vl1 vf2Q vf2P0 vl0 vlsec vltan vqF4 vqZ vqXmZ vHess vDx
        (h1 : v7m ≠ 0) (h2 : vl1 ≠ 0) (h3 : vf2Q ≠ 0) (h4 : vf2P0 ≠ 0) (h5 : vl0 ≠ 0) (h6 : vlsec ≠ 0)
        (h7 : vltan ≠ 0) (h8 : vqF4 ≠ 0) (h9 : vqZ ≠ 0) (h10 : vqXmZ ≠ 0) (h11 : vHess ≠ 0) (h12 : vDx ≠ 0)
      simp only [zpow_neg, zpow_ofNat]; field_simp :
      ∀ (v7m vl1 vf2Q vf2P0 vl0 vlsec vltan vqF4 vqZ vqXmZ vHess vDx : ℚ_[7]),
        v7m ≠ 0 → vl1 ≠ 0 → vf2Q ≠ 0 → vf2P0 ≠ 0 → vl0 ≠ 0 → vlsec ≠ 0 → vltan ≠ 0 →
        vqF4 ≠ 0 → vqZ ≠ 0 → vqXmZ ≠ 0 → vHess ≠ 0 → vDx ≠ 0 →
        ((vf2Q / vl1 ^ 3 / vf2P0) ^ (-3 : ℤ)) *
        ((vHess * vl1 / vltan ^ 2) / (vDx / vlsec ^ 2)) *
        ((v7m ^ 1 * vqXmZ / vl1) ^ (-3 : ℤ)) *
        (((v7m ^ 4 * vqF4) ^ 3 * vDx * vl0 ^ 13) / ((v7m ^ 1 * vqZ) ^ 9 * vHess * vl1 ^ 13)) =
        (vf2P0 ^ 3 * vlsec ^ 2 * vqF4 ^ 3 * vl0 ^ 13) / (vf2Q ^ 3 * vltan ^ 2 * vqZ ^ 9 * vqXmZ ^ 3))
      _ _ _ _ _ _ _ _ _ _ _ _ h7m_ne hl1_ne hf2Q_ne hf2P0_ne hl0_ne hlsec_ne hltan_ne hqF4_ne hqZ_ne hqXmZ_ne hHess_ne hDx_ne
  have h0 := congrArg (fun x => mod5To49 (PadicInt.toZModPow 5 x)) h1'
  rw [map_zero, map_zero] at h0; rw [← h0]
  let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P3).x0) (PowerSeries.C (diskSpec .P3).y0)
    (PowerSeries.C (diskSpec .P3).z0) (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS
  have hmT2 : ∀ j : Fin 3, mod5To49 (PadicInt.toZModPow 5 (m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P1_B3 j) (m0_2 j) (h0_2 j) (h1_2 j)))) =
      henselM49 (t2P1_m4 j) (t2P1_s5 j) (mod5To49 (PadicInt.toZModPow 5 m)) := fun j =>
    mod5To49_hensel_root 3 (t2P1_B3 j) fA2 (m0_2 j) (h0_2 j) (h1_2 j) (t2P1_m4 j) (t2P1_s5 j) (hm4_2 j) (hs5_2 j) m
  have hmS1 : mod5To49 (PadicInt.toZModPow 5 (m0_s1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P4 m0_s1 h0_s1 h1_s1))) =
      henselM49 0 secP1_s5_1 (mod5To49 (PadicInt.toZModPow 5 m)) :=
    mod5To49_hensel_root 1 .P4 LsecPS m0_s1 h0_s1 h1_s1 0 secP1_s5_1 hm4_s1 hs5_s1 m
  have hmS2 : mod5To49 (PadicInt.toZModPow 5 (m0_s2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P5 m0_s2 h0_s2 h1_s2))) =
      henselM49 0 secP1_s5_2 (mod5To49 (PadicInt.toZModPow 5 m)) :=
    mod5To49_hensel_root 1 .P5 LsecPS m0_s2 h0_s2 h1_s2 0 secP1_s5_2 hm4_s2 hs5_s2 m
  have hcomb_eq : mod5To49 (PadicInt.toZModPow 5 (
      -trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P1 m))) +
      log7 ((ev pU1 : ℚ_[7]) / (ev qU1 : ℚ_[7])) +
      10 * h7LocQ7 (ptDiv0Q7 .P1 m) baseOffsetQ7 - 3 * h7LocQ7 (ptDiv0Q7 .P1 m) (WBasisQ7 0) +
      8 * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P3) + 5 * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P4) +
      8 * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P5) + 3 * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P6) +
      3 * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .V0) + 3 * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .V3) +
      3 * ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P1 m) ⟨tinyDiv [(t2P1_B3 j, m0_2 j + m * ev (henselRootPSFromTilde 3 fA2 (t2P1_B3 j) (m0_2 j) (h0_2 j) (h1_2 j)), 0)], degDiv_tinyDiv _⟩ +
      2 * (h7LocQ7 (ptDiv0Q7 .P1 m) ⟨tinyDiv [(.P4, m0_s1 + m * ev (henselRootPSFromTilde 1 LsecPS .P4 m0_s1 h0_s1 h1_s1), 0)], degDiv_tinyDiv _⟩ +
           h7LocQ7 (ptDiv0Q7 .P1 m) ⟨tinyDiv [(.P5, m0_s2 + m * ev (henselRootPSFromTilde 1 LsecPS .P5 m0_s2 h0_s2 h1_s2), 0)], degDiv_tinyDiv _⟩))) =
      p1H1_49 (mod5To49 (PadicInt.toZModPow 5 m)) := by
    have hmT2_0 := hmT2 0; have hmT2_1 := hmT2 1; have hmT2_2 := hmT2 2
    dsimp only [t2P1_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hmT2_0 hmT2_1 hmT2_2
    dsimp only [ev]
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, Fin.sum_univ_three,
      t2P1_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      toZModPow5_trueGlobalQ1_disk, mod5To49_globalQ1Disk5,
      mod5To49_log7_unit_div_N2 hpU1_u hqU1_u hpU1_M2 hqU1_M2,
      toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To49_h7TinyBaseOffset5,
      toZModPow5_h7LocQ7_ptDiv0_WBasis, mod5To49_h7TinyW5,
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .P3 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .P4 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .P5 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .P6 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .V0 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .V3 (by decide) (by decide),
      mod5To49_h7TinyBaseAlt5]
    rw [mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P1 .P3 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P1 .V0 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P1 .V3 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P1 .P4 (by decide) (by decide),
      mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P1 .P5 (by decide) (by decide),
      hmT2_0, hmT2_1, hmT2_2, hmS1, hmS2]
    unfold p1H1_49 p1Base49 p1Tiny49 p1Off49 p1W49; ring
  rw [← hcomb_eq]; congr 2
  dsimp only [ev, p, f2QPS, f2P0PS, fA2, LsecPS] at hlog_comb ⊢
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    rlineWDiv_one, add_zero, Fin.sum_univ_three, t2P1_B3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Int.cast_one, one_mul]
  linear_combination -hlog_comb


private lemma p1_c0_zero
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7]))
    (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (T2_0 T3_0 : Stage2.Div ℚ_[7])
    (hT2_0 : IsChowWDiv 3 T2_0 (t2DenW (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2))
    (hT3_0 : IsChowWDiv 4 T3_0 (qcT3DenW (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2))
    (hfA20_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P1_fA0Q)
    (hfA30_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P1_fA0Q)
    (hdiv20_all : let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2);
      ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q = ([1].map (RLineF ℚ_[7])).sum + ([(.P4, 1), (.P5, 1), (.P6, 1)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum + T2_0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t2P1_B3 j) (m0_2 j))) 1)
    (hdiv30_all : let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3);
      ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q = ([1].map (RLineF ℚ_[7])).sum + ([(.P4, 2)].map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum + T3_0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t3P1_B3 j) (m0_3 j))) 1)
    (qG5 qF4 qZ : PowerSeries ℤ_[7])
    (hqG5_c0 : ((PowerSeries.constantCoeff qG5 : ℤ_[7]) : ℚ_[7]) = (p1_g5_Q6.coeff ⟨5, by omega⟩ : ℚ_[7]))
    (hqF4_c0 : ((PowerSeries.constantCoeff qF4 : ℤ_[7]) : ℚ_[7]) = (p1_f4_Q5.coeff ⟨4, by omega⟩ : ℚ_[7]))
    (hqZ_c0 : ((PowerSeries.constantCoeff qZ : ℤ_[7]) : ℚ_[7]) = (p1_z_Q2.coeff ⟨1, by omega⟩ : ℚ_[7])) :
    let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS
    let f2P0PS := Stage2.evalV 3 fA2 1 0 0
    let f3QPS := Stage2.evalV 3 fA3 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS
    let f3P0PS := Stage2.evalV 3 fA3 1 0 0
    let xmyzPS := (diskSpec .P1).xPS - (diskSpec .P1).yPS - (diskSpec .P1).zPS
    let l1PS := (diskSpec .P1).xPS + (diskSpec .P1).yPS + (diskSpec .P1).zPS
    let pU2 := -(f3P0PS * f2QPS * qG5 * xmyzPS)
    let qU2 := f3QPS * f2P0PS * qF4 * qZ * l1PS
    (4 : ℤ_[7]) * (
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P1 0))) +
      log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) -
      h7LocQ7 (baseDiv0Q7 .P1) baseOffsetQ7 -
      h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P2) -
      2 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P3) +
      2 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P4) -
      2 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P5) -
      h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P6) +
      h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .V1) -
      h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .V3) +
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P1) ⟨tinyDiv [(t3P1_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P1) ⟨tinyDiv [(t2P1_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) = 0 := by
  intro f2QPS f2P0PS f3QPS f3P0PS xmyzPS l1PS pU2 qU2
  rcases hdiv20_all with ⟨hf20_ne, hdiv20⟩
  rcases hdiv30_all with ⟨hf30_ne, hdiv30⟩
  have h30_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P1_fA0Q ≠ 0 := hfA30_rat ▸ hf30_ne
  have h20_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P1_fA0Q ≠ 0 := hfA20_rat ▸ hf20_ne
  have hA_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P1_F) ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨(3, 0, 0), by decide⟩; simp [Stage2.mapV, zrA_P1_F, mkV3] at h
  have hB_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P1_F) ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨(2, 0, 1), by decide⟩; simp [Stage2.mapV, zrB_P1_F, mkV3] at h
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
  have hAZ_eq : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P1_F) =
      Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P1_F) := by funext e; simp [Stage2.mapV]
  have hBZ_eq : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrB_P1_F) =
      Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P1_F) := by funext e; simp [Stage2.mapV]
  have hdivA := zrA_P1_divHom T3_0 hT3_0 (hAZ_eq.symm ▸ hA_ne)
  have hdivB := zrB_P1_divHom T2_0 hT2_0 (hBZ_eq.symm ▸ hB_ne)
  let u :=
    (Stage2.toFuncFieldUnit 3 _ h30_ne) ^ (4 : ℤ) *
    (Stage2.toFuncFieldUnit 3 _ hA_ne) ^ (-4 : ℤ) *
    (Stage2.toFuncFieldUnit 3 _ hB_ne) ^ (4 : ℤ) *
    (Stage2.toFuncFieldUnit 3 _ h20_ne) ^ (-4 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hL1_ne) ^ (4 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hZ_ne) ^ (-1 : ℤ) *
    (Stage2.toFuncFieldUnit 2 _ hY2_ne) ^ (-2 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hXmZ_ne) ^ (1 : ℤ)
  have hdiv_u : Stage2.divFunc u =
      (7 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3 - (7 : ℤ) • baseAltQ7 .P4 - baseAltQ7 .P5 -
      (4 : ℤ) • baseOffsetQ7 - (4 : ℤ) • baseAltQ7 .P2 - (8 : ℤ) • baseAltQ7 .P3 +
      (8 : ℤ) • baseAltQ7 .P4 - (8 : ℤ) • baseAltQ7 .P5 - (4 : ℤ) • baseAltQ7 .P6 +
      (4 : ℤ) • baseAltQ7 .V1 - (4 : ℤ) • baseAltQ7 .V3 +
      (4 : ℤ) • ∑ j : Fin 3, ⟨tinyDiv [(t3P1_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      (4 : ℤ) • ∑ j : Fin 3, ⟨tinyDiv [(t2P1_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
    apply Subtype.ext; change Stage2.divFuncRaw u = _
    simp only [u, Stage2.divFuncRaw_mul, divFuncRaw_zpow, divFuncRaw_toFuncFieldUnit_eq]
    have hdiv30' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P1_fA0Q) h30_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3)) hf30_ne := by congr 1; exact hfA30_rat.symm
    have hdiv20' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P1_fA0Q) h20_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2)) hf20_ne := by congr 1; exact hfA20_rat.symm
    have hdivA' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrA_P1_F)) hA_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrA_P1_F)) (hAZ_eq.symm ▸ hA_ne) := by congr 1
    have hdivB' : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) zrB_P1_F)) hB_ne =
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) zrB_P1_F)) (hBZ_eq.symm ▸ hB_ne) := by congr 1
    have hdivL1' : Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (1 : ℚ) 1 1)) hL1_ne = D0_altQ7 + RLineF ℚ_[7] 0 := by
      have h1 : Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) (Stage2.linFormV1 (1 : ℚ) 1 1)) hL1_ne = Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne := by congr 1
      rw [h1]; unfold D0_altQ7; abel
    rw [hdiv30', hdiv30, hdiv20', hdiv20, hdivA', hdivA, hdivB', hdivB, hdivL1', divHom_Z_Q7_occ hZ_ne, divHom_Y2mXZ_Q7_occ hY2_ne, divHom_XmZ_Q7_occ hXmZ_ne]
    ext pl
    simp only [Fin.sum_univ_three, AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul,
      baseAltQ7, baseOffsetQ7, tinyDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      t3P1_B3, t2P1_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      smul_eq_mul, add_zero]
    ring
  have hlead := (p1_uConst_lead h30_ne h20_ne hA_ne hB_ne hL1_ne hZ_ne hY2_ne hXmZ_ne).2
  have hloc_u : h7LocQ7 (baseDiv0Q7 .P1) (Stage2.divFunc u) =
      -4 * trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P1 0))) -
      4 * h7LocQ7 (baseDiv0Q7 .P1) baseOffsetQ7 -
      4 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P2) -
      8 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P3) +
      8 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P4) -
      8 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P5) -
      4 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P6) +
      4 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .V1) -
      4 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .V3) +
      4 * ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P1) ⟨tinyDiv [(t3P1_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      4 * ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P1) ⟨tinyDiv [(t2P1_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
    have hdB : ∀ (B : Disk11), B ≠ .P1 → B ≠ .P0 → Disjoint (baseDiv0Q7 .P1).1.support (baseAltQ7 B).1.support :=
      fun B h1 h0 => disjoint_ptDiv0Q7_baseAltQ7 .P1 B h1.symm h0 0
    have hdT : ∀ (B : Disk11) (x : ℤ_[7]), B ≠ .P1 → B ≠ .P0 → Disjoint (baseDiv0Q7 .P1).1.support (tinyDiv [(B, x, 0)]).support :=
      fun B x h1 h0 => disjoint_ptDiv0Q7_tinyDiv1 .P1 B h1 h0 0 x
    have hdO : Disjoint (baseDiv0Q7 .P1).1.support baseOffsetQ7.1.support := disjoint_ptDiv0Q7_baseOffsetQ7 .P1 0
    have hd_EP1 : Disjoint (baseDiv0Q7 .P1).1.support
        ((7 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3 - (7 : ℤ) • baseAltQ7 .P4 - baseAltQ7 .P5).1.support :=
      disjoint_support_sub (disjoint_support_sub (disjoint_support_add
        (Disjoint.mono_right (support_zsmul_subset (7 : ℤ) _) (hdB .P2 (by decide) (by decide)))
        (hdB .P3 (by decide) (by decide)))
        (Disjoint.mono_right (support_zsmul_subset (7 : ℤ) _) (hdB .P4 (by decide) (by decide))))
        (hdB .P5 (by decide) (by decide))
    have hd_t3 : Disjoint (baseDiv0Q7 .P1).1.support (∑ j : Fin 3, (⟨tinyDiv [(t3P1_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7])).1.support := by
      rw [Fin.sum_univ_three]
      exact disjoint_support_add (disjoint_support_add (hdT (t3P1_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P1_B3 1) (m0_3 1) (by decide) (by decide))) (hdT (t3P1_B3 2) (m0_3 2) (by decide) (by decide))
    have hd_t2 : Disjoint (baseDiv0Q7 .P1).1.support (∑ j : Fin 3, (⟨tinyDiv [(t2P1_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7])).1.support := by
      rw [Fin.sum_univ_three]
      exact disjoint_support_add (disjoint_support_add (hdT (t2P1_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P1_B3 1) (m0_2 1) (by decide) (by decide))) (hdT (t2P1_B3 2) (m0_2 2) (by decide) (by decide))
    rw [hdiv_u]
    have h1 := disjoint_support_sub hd_EP1 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) hdO)
    have h2 := disjoint_support_sub h1 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) (hdB .P2 (by decide) (by decide)))
    have h3 := disjoint_support_sub h2 (Disjoint.mono_right (support_zsmul_subset (8 : ℤ) _) (hdB .P3 (by decide) (by decide)))
    have h4 := disjoint_support_add h3 (Disjoint.mono_right (support_zsmul_subset (8 : ℤ) _) (hdB .P4 (by decide) (by decide)))
    have h5 := disjoint_support_sub h4 (Disjoint.mono_right (support_zsmul_subset (8 : ℤ) _) (hdB .P5 (by decide) (by decide)))
    have h6 := disjoint_support_sub h5 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) (hdB .P6 (by decide) (by decide)))
    have h7 := disjoint_support_add h6 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) (hdB .V1 (by decide) (by decide)))
    have h8 := disjoint_support_sub h7 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) (hdB .V3 (by decide) (by decide)))
    have h9 := disjoint_support_add h8 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) hd_t3)
    rw [h7LocQ7_sub_right h9 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) hd_t2),
      h7LocQ7_add_right h8 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) hd_t3),
      h7LocQ7_sub_right h7 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) (hdB .V3 (by decide) (by decide))),
      h7LocQ7_add_right h6 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) (hdB .V1 (by decide) (by decide))),
      h7LocQ7_sub_right h5 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) (hdB .P6 (by decide) (by decide))),
      h7LocQ7_sub_right h4 (Disjoint.mono_right (support_zsmul_subset (8 : ℤ) _) (hdB .P5 (by decide) (by decide))),
      h7LocQ7_add_right h3 (Disjoint.mono_right (support_zsmul_subset (8 : ℤ) _) (hdB .P4 (by decide) (by decide))),
      h7LocQ7_sub_right h2 (Disjoint.mono_right (support_zsmul_subset (8 : ℤ) _) (hdB .P3 (by decide) (by decide))),
      h7LocQ7_sub_right h1 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) (hdB .P2 (by decide) (by decide))),
      h7LocQ7_sub_right hd_EP1 (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) hdO),
      h7LocQ7_zsmul_right 4 hd_t2, h7LocQ7_zsmul_right 4 hd_t3,
      h7LocQ7_zsmul_right 4 (hdB .V3 (by decide) (by decide)), h7LocQ7_zsmul_right 4 (hdB .V1 (by decide) (by decide)),
      h7LocQ7_zsmul_right 4 (hdB .P6 (by decide) (by decide)), h7LocQ7_zsmul_right 8 (hdB .P5 (by decide) (by decide)),
      h7LocQ7_zsmul_right 8 (hdB .P4 (by decide) (by decide)), h7LocQ7_zsmul_right 8 (hdB .P3 (by decide) (by decide)),
      h7LocQ7_zsmul_right 4 (hdB .P2 (by decide) (by decide)), h7LocQ7_zsmul_right 4 hdO]
    have hG1 := trueGlobalQ2_P1_eq
    have hEP1_eq : (7 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3 - (7 : ℤ) • baseAltQ7 .P4 - baseAltQ7 .P5 =
        (7 : ℤ) • (baseDiv0Q7 .P2 - baseDiv0Q7 .P4) + (baseDiv0Q7 .P3 - baseDiv0Q7 .P5) := by
      apply Subtype.ext; ext v
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, baseAltQ7, baseDiv0Q7,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    have hsum3 : h7LocQ7 (baseDiv0Q7 .P1) (∑ j : Fin 3, ⟨tinyDiv [(t3P1_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) =
        ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P1) ⟨tinyDiv [(t3P1_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three,
        h7LocQ7_add_right (disjoint_support_add (hdT (t3P1_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P1_B3 1) (m0_3 1) (by decide) (by decide))) (hdT (t3P1_B3 2) (m0_3 2) (by decide) (by decide)),
        h7LocQ7_add_right (hdT (t3P1_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P1_B3 1) (m0_3 1) (by decide) (by decide))]
    have hsum2 : h7LocQ7 (baseDiv0Q7 .P1) (∑ j : Fin 3, ⟨tinyDiv [(t2P1_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) =
        ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P1) ⟨tinyDiv [(t2P1_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three,
        h7LocQ7_add_right (disjoint_support_add (hdT (t2P1_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P1_B3 1) (m0_2 1) (by decide) (by decide))) (hdT (t2P1_B3 2) (m0_2 2) (by decide) (by decide)),
        h7LocQ7_add_right (hdT (t2P1_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P1_B3 1) (m0_2 1) (by decide) (by decide))]
    rw [hEP1_eq, hsum3, hsum2]; push_cast; linear_combination hG1
  have hpq0 : ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) = (1 : ℚ_[7]) / 2 := by
    have hev0 : ∀ p : PowerSeries ℤ_[7], evalPS 0 (dvd_zero 7) p = PowerSeries.constantCoeff p := fun p => evalPSFun_zero_arg p
    rw [hev0 pU2, hev0 qU2]
    have hP1c0 : algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P1).xPS) = 0 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P1).yPS) = 1 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P1).zPS) = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P1).coeff0_coords.1]; simp [diskSpec]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P1).coeff0_coords.2.1]; simp [diskSpec]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P1).coeff0_coords.2.2]; simp [diskSpec]
    have hf3P0_0 : ((PowerSeries.constantCoeff f3P0PS : ℤ_[7]) : ℚ_[7]) = (3 : ℚ_[7]) / 17 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA3 1 0 0)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA30_rat, map_one, map_zero, map_one, map_zero,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t3P1_fA0Q 1 0 0 = (3 : ℚ) / 17)
    have hf2P0_0 : ((PowerSeries.constantCoeff f2P0PS : ℤ_[7]) : ℚ_[7]) = 45 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA2 1 0 0)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA20_rat, map_one, map_zero, map_one, map_zero,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P1_fA0Q 1 0 0 = 45)
    have hf3Q_0 : ((PowerSeries.constantCoeff f3QPS : ℤ_[7]) : ℚ_[7]) = (-27 : ℚ_[7]) / 17 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA3 _ _ _)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA30_rat, hP1c0.1, hP1c0.2.1, hP1c0.2.2,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t3P1_fA0Q 0 1 0 = (-27 : ℚ) / 17)
    have hf2Q_0 : ((PowerSeries.constantCoeff f2QPS : ℤ_[7]) : ℚ_[7]) = 135 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA2 _ _ _)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA20_rat, hP1c0.1, hP1c0.2.1, hP1c0.2.2,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P1_fA0Q 0 1 0 = 135)
    have hxmyz_0 : ((PowerSeries.constantCoeff xmyzPS : ℤ_[7]) : ℚ_[7]) = -1 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff xmyzPS) = -1
      simp only [xmyzPS, map_sub, hP1c0.1, hP1c0.2.1, hP1c0.2.2]; norm_num
    have hl1_0 : ((PowerSeries.constantCoeff l1PS : ℤ_[7]) : ℚ_[7]) = 1 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff l1PS) = 1
      simp only [l1PS, map_add, hP1c0.1, hP1c0.2.1, hP1c0.2.2]; norm_num
    simp only [pU2, qU2, map_neg, map_mul, PadicInt.coe_neg, PadicInt.coe_mul, hf3P0_0, hf2Q_0, hqG5_c0, hxmyz_0,
      hf3Q_0, hf2P0_0, hqF4_c0, hqZ_c0, hl1_0]
    norm_num [p1_g5_Q6, p1_f4_Q5, p1_z_Q2]
  have hlog_sum : log7 (-16 : ℚ_[7]) + 4 * log7 ((1 : ℚ_[7]) / 2) = 0 := by
    have h4 : (4 : ℤ_[7]) * log7 ((1 : ℚ_[7]) / 2) = log7 (((1 : ℚ_[7]) / 2) ^ (4 : ℕ)) := by
      simpa using (log7_pow (by norm_num : ((1 : ℚ_[7]) / 2) ≠ 0) 4).symm
    rw [h4, ← log7_mul (by norm_num) (by norm_num), show (-16 : ℚ_[7]) * ((1 : ℚ_[7]) / 2) ^ (4 : ℕ) = -1 by norm_num, log7_neg_one_eq_zero]
  rw [hpq0]; linear_combination hloc_u.symm + hlead + hlog_sum

private lemma p1_H2_zero
    (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2))
    (h2 : qcH2 .P1 m T2_div T3_div hT2.deg hT3.deg = 0)
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P1_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P1_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P1_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P1_B3 j)))) ≠ 0)
    (hf2Q_5 : toModSer5 (Stage2.evalV 3 fA2 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = p1_f2Q_5)
    (hf2P0_5 : toModSer5 (Stage2.evalV 3 fA2 1 0 0) = p1_f2P0_5)
    (hf3Q_5 : toModSer5 (Stage2.evalV 3 fA3 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = p1_f3Q_5)
    (hf3P0_5 : toModSer5 (Stage2.evalV 3 fA3 1 0 0) = p1_f3P0_5)
    (hxmyz_5 : toModSer5 ((diskSpec .P1).xPS - (diskSpec .P1).yPS - (diskSpec .P1).zPS) = p1_xmyz_5)
    (hT2_all :
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) : ℚ_[7]) ≠ 0 →
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7]) ≠ 0 →
      let mB : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P1_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2P1_m4 j) (t2P1_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .P1 m).1.support (subD0Q7 3 T2_div hT2.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .P1 m) (subD0Q7 3 T2_div hT2.deg) =
        log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) : ℚ_[7]) /
          (((diskParam .P1 m).1 : ℚ_[7]) + (diskParam .P1 m).2.1 + (diskParam .P1 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7])) +
        (([1].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P1 m) baseOffsetQ7 +
        ([1].map (fun l => h7LocQ7 (ptDiv0Q7 .P1 m) (rlineWDiv l))).sum -
        ([(.P4, (1 : ℤ)), (.P5, 1), (.P6, 1)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 (t2P1_B3 j)) + h7LocQ7 (ptDiv0Q7 .P1 m) ⟨tinyDiv [(t2P1_B3 j, mB j, 0)], degDiv_tinyDiv _⟩))
    (hT3_all :
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) : ℚ_[7]) ≠ 0 →
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7]) ≠ 0 →
      let mB : Fin 3 → ℤ_[7] := fun j => m0_3 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA3 (t3P1_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3P1_m4 j) (t3P1_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .P1 m).1.support (subD0Q7 4 T3_div hT3.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .P1 m) (subD0Q7 4 T3_div hT3.deg) =
        log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) : ℚ_[7]) /
          (((diskParam .P1 m).1 : ℚ_[7]) + (diskParam .P1 m).2.1 + (diskParam .P1 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7])) +
        (([1].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P1 m) baseOffsetQ7 +
        ([1].map (fun l => h7LocQ7 (ptDiv0Q7 .P1 m) (rlineWDiv l))).sum -
        ([(.P4, (2 : ℤ))].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 (t3P1_B3 j)) + h7LocQ7 (ptDiv0Q7 .P1 m) ⟨tinyDiv [(t3P1_B3 j, mB j, 0)], degDiv_tinyDiv _⟩))
    (qG5 qF4 qZ : PowerSeries ℤ_[7])
    (hqG5_u : PadicInt.toZMod (PowerSeries.constantCoeff qG5) ≠ 0)
    (hqF4_u : PadicInt.toZMod (PowerSeries.constantCoeff qF4) ≠ 0)
    (hqZ_u : PadicInt.toZMod (PowerSeries.constantCoeff qZ) ≠ 0)
    (hg5_ev : evalPS (7 * m) (dvd_mul_right 7 m) (qcG5Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = (7 * m) ^ 5 * evalPS (7 * m) (dvd_mul_right 7 m) qG5)
    (hf4_ev : evalPS (7 * m) (dvd_mul_right 7 m) (qcF4Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = (7 * m) ^ 4 * evalPS (7 * m) (dvd_mul_right 7 m) qF4)
    (hz_ev : evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec .P1).zPS = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) qZ) :
    let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS
    let f2P0PS := Stage2.evalV 3 fA2 1 0 0
    let f3QPS := Stage2.evalV 3 fA3 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS
    let f3P0PS := Stage2.evalV 3 fA3 1 0 0
    let xmyzPS := (diskSpec .P1).xPS - (diskSpec .P1).yPS - (diskSpec .P1).zPS
    let l1PS := (diskSpec .P1).xPS + (diskSpec .P1).yPS + (diskSpec .P1).zPS
    let pU2 := -(f3P0PS * f2QPS * qG5 * xmyzPS)
    let qU2 := f3QPS * f2P0PS * qF4 * qZ * l1PS
    let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P1_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : Fin 3 → ℤ_[7] := fun j => m0_3 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA3 (t3P1_B3 j) (m0_3 j) (h0_3 j) (h1_3 j));
    (-trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P1 m)))) +
    log7 ((evalPS (7 * m) (dvd_mul_right 7 m) pU2 : ℚ_[7]) / (evalPS (7 * m) (dvd_mul_right 7 m) qU2 : ℚ_[7])) -
    h7LocQ7 (ptDiv0Q7 .P1 m) baseOffsetQ7 -
    h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P2) -
    2 * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P3) +
    2 * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P4) -
    2 * h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P5) -
    h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P6) +
    h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .V1) -
    h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .V3) +
    (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P1 m) ⟨tinyDiv [(t3P1_B3 j, mB3 j, 0)], degDiv_tinyDiv _⟩) -
    (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P1 m) ⟨tinyDiv [(t2P1_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩) = 0 := by
  intro f2QPS f2P0PS f3QPS f3P0PS xmyzPS l1PS pU2 qU2 mB2 mB3
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let p := diskParam .P1 m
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
  have hxmyz_u : PadicInt.toZMod (PowerSeries.constantCoeff xmyzPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 xmyzPS).c0 ≠ 0; rw [hxmyz_5]; decide
  rcases hT2_all (hne_u f2QPS hf2Q_u) (hne_u f2P0PS hf2P0_u) with ⟨_, hd_T2, hv_T2⟩
  rcases hT3_all (hne_u f3QPS hf3Q_u) (hne_u f3P0PS hf3P0_u) with ⟨_, hd_T3, hv_T3⟩
  rcases h7LocQ7_ptDiv0_baseAlt_P1_move m hm with ⟨hd_P1, hv_P1⟩
  have hd_P2 := disjoint_ptDiv0Q7_baseAltQ7 .P1 .P2 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .P1 .P4 (by decide) (by decide) m
  have hd_2P2 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P2
  have hd_2P4 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P4
  have hd_a := disjoint_support_sub hd_T3 hd_T2
  have hd_b := disjoint_support_sub hd_a hd_P1
  have hd_c := disjoint_support_add hd_b hd_2P2
  have h2' := h2; unfold qcH2 at h2'
  rw [Eclean2Q7_eq, h7LocQ7_sub_right hd_c hd_2P4, h7LocQ7_add_right hd_b hd_2P2,
    h7LocQ7_sub_right hd_a hd_P1, h7LocQ7_sub_right hd_T3 hd_T2,
    h7LocQ7_zsmul_right 2 hd_P2, h7LocQ7_zsmul_right 2 hd_P4, hv_T3, hv_T2, hv_P1] at h2'
  have hlog_comb :
      -log7 (((ev f3QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7])) +
      log7 (((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7])) +
      log7 (((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7])) +
      log7 (qcPsi2Q7 .P1 m) =
      log7 ((ev pU2 : ℚ_[7]) / (ev qU2 : ℚ_[7])) := by
    have h7m_ne : ((7 * m : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
    have hl1_ne : ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P1 m
    have hf2Q_ne := hne_u f2QPS hf2Q_u; have hf2P0_ne := hne_u f2P0PS hf2P0_u
    have hf3Q_ne := hne_u f3QPS hf3Q_u; have hf3P0_ne := hne_u f3P0PS hf3P0_u
    have hxmyz_ne := hne_u xmyzPS hxmyz_u; have hqG5_ne := hne_u qG5 hqG5_u; have hqF4_ne := hne_u qF4 hqF4_u; have hqZ_ne := hne_u qZ hqZ_u
    have hxmz_ne : ((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := by
      have h : p.1 - p.2.2 = ev ((diskSpec .P1).xPS - (diskSpec .P1).zPS) := by simp [ev, p, map_sub]; rfl
      rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p1_xmz_Q2 p1_xmz_Q2_eq (by decide) p1_xmz_M5 p1_xmz_M5_eq (by decide) with
        ⟨_, hu, _, _, hev⟩
      rw [h, show ev ((diskSpec .P1).xPS - (diskSpec .P1).zPS) = (7 * m) ^ 1 * ev _ from hev m, PadicInt.coe_mul, PadicInt.coe_pow]
      exact mul_ne_zero (pow_ne_zero 1 h7m_ne) (hne_u _ hu)
    have hL1_coe : ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) = (p.1 : ℚ_[7]) + p.2.1 + p.2.2 := by simp
    have hL1_ev : ev l1PS = p.1 + p.2.1 + p.2.2 := by simp only [ev, p, l1PS, map_add]; rfl
    have hp2N : ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        -((ev (qcG5Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) : ℚ_[7]) * (ev xmyzPS : ℚ_[7])) := by
      have h : qcPsi2Num p.1 p.2.1 p.2.2 = -(ev (qcG5Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) * ev xmyzPS) := by
        simp only [ev, p, qcPsi2Num, qcG5Prim, xmyzPS, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_neg, PadicInt.coe_mul]
    have hp2D : ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (qcF4Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) : ℚ_[7]) *
        ((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) * (ev (diskSpec .P1).zPS : ℚ_[7]) := by
      have h : qcPsi2Den p.1 p.2.1 p.2.2 =
          ev (qcF4Prim (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) * (p.1 - p.2.2) * ev (diskSpec .P1).zPS := by
        simp only [ev, p, qcPsi2Den, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul]
    have hA_ne : ((ev f3QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf3Q_ne (pow_ne_zero 3 hl1_ne)) hf3P0_ne
    have hB_ne : ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf2Q_ne (pow_ne_zero 3 hl1_ne)) hf2P0_ne
    have hC_ne : ((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 :=
      div_ne_zero hxmz_ne (hL1_coe.symm ▸ hl1_ne)
    have hD_ne : qcPsi2Q7 .P1 m ≠ 0 := by
      unfold qcPsi2Q7; dsimp only; change ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0
      rw [hp2N, hp2D, show ev (qcG5Prim _ _ _) = (7 * m) ^ 5 * ev qG5 from hg5_ev,
        show ev (qcF4Prim _ _ _) = (7 * m) ^ 4 * ev qF4 from hf4_ev, show ev (diskSpec .P1).zPS = (7 * m) ^ 1 * ev qZ from hz_ev]
      simp only [PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 h7m_ne) hqG5_ne) hxmyz_ne))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h7m_ne) hqF4_ne) hxmz_ne) (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqZ_ne))
    rw [← log7_inv, ← log7_mul (inv_ne_zero hA_ne) hB_ne,
      ← log7_mul (mul_ne_zero (inv_ne_zero hA_ne) hB_ne) hC_ne,
      ← log7_mul (mul_ne_zero (mul_ne_zero (inv_ne_zero hA_ne) hB_ne) hC_ne) hD_ne]
    congr 1; unfold qcPsi2Q7; dsimp only
    change (((ev f3QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7]))⁻¹ * _ * _ *
      (((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) = _
    rw [hp2N, hp2D, show ev (qcG5Prim _ _ _) = (7 * m) ^ 5 * ev qG5 from hg5_ev,
      show ev (qcF4Prim _ _ _) = (7 * m) ^ 4 * ev qF4 from hf4_ev, show ev (diskSpec .P1).zPS = (7 * m) ^ 1 * ev qZ from hz_ev]
    simp only [pU2, qU2, map_neg, map_mul, hL1_ev, hL1_coe, PadicInt.coe_neg, PadicInt.coe_mul, PadicInt.coe_pow]
    exact (by
      intro v7m vl1 vf2Q vf2P0 vf3Q vf3P0 vxmyz vqG5 vqF4 vqZ vxmz
        (h1 : v7m ≠ 0) (h2 : vl1 ≠ 0) (h3 : vf2Q ≠ 0) (h4 : vf2P0 ≠ 0) (h5 : vf3Q ≠ 0) (h6 : vf3P0 ≠ 0)
        (h7 : vxmyz ≠ 0) (h8 : vqG5 ≠ 0) (h9 : vqF4 ≠ 0) (h10 : vqZ ≠ 0) (h11 : vxmz ≠ 0)
      field_simp :
      ∀ (v7m vl1 vf2Q vf2P0 vf3Q vf3P0 vxmyz vqG5 vqF4 vqZ vxmz : ℚ_[7]),
        v7m ≠ 0 → vl1 ≠ 0 → vf2Q ≠ 0 → vf2P0 ≠ 0 → vf3Q ≠ 0 → vf3P0 ≠ 0 →
        vxmyz ≠ 0 → vqG5 ≠ 0 → vqF4 ≠ 0 → vqZ ≠ 0 → vxmz ≠ 0 →
        ((vf3Q / vl1 ^ 3 / vf3P0)⁻¹) * (vf2Q / vl1 ^ 3 / vf2P0) * (vxmz / vl1) *
        ((-(v7m ^ 5 * vqG5 * vxmyz)) / (v7m ^ 4 * vqF4 * vxmz * (v7m ^ 1 * vqZ))) =
        (-(vf3P0 * vf2Q * vqG5 * vxmyz)) / (vf3Q * vf2P0 * vqF4 * vqZ * vl1))
      _ _ _ _ _ _ _ _ _ _ _ h7m_ne hl1_ne hf2Q_ne hf2P0_ne hf3Q_ne hf3P0_ne hxmyz_ne hqG5_ne hqF4_ne hqZ_ne hxmz_ne
  dsimp only [ev, p, f2QPS, f2P0PS, f3QPS, f3P0PS, mB2, mB3] at hlog_comb h2' ⊢
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    rlineWDiv_one, add_zero, Fin.sum_univ_three, Int.cast_one, one_mul, Int.cast_ofNat] at h2' ⊢
  rw [show baseAltQ7 (t3P1_B3 0) = baseAltQ7 .P2 from rfl, show baseAltQ7 (t3P1_B3 1) = baseAltQ7 .V0 from rfl,
    show baseAltQ7 (t3P1_B3 2) = baseAltQ7 .V1 from rfl, show baseAltQ7 (t2P1_B3 0) = baseAltQ7 .P3 from rfl,
    show baseAltQ7 (t2P1_B3 1) = baseAltQ7 .V0 from rfl, show baseAltQ7 (t2P1_B3 2) = baseAltQ7 .V3 from rfl] at h2'
  linear_combination h2' - hlog_comb

private lemma p1_g2_mod49
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P1_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P1_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P1_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P1_B3 j)))) ≠ 0)
    (hm4_2 : ∀ j, PadicInt.toZModPow 4 (m0_2 j) = (t2P1_m4 j : ZMod (7 ^ 4)))
    (hs5_2 : ∀ j, toModSer5 (henselRootPSFrom 3 fA2 (t2P1_B3 j) (m0_2 j) (h0_2 j) (h1_2 j)) = t2P1_s5 j)
    (hm4_3 : ∀ j, PadicInt.toZModPow 4 (m0_3 j) = (t3P1_m4 j : ZMod (7 ^ 4)))
    (hs5_3 : ∀ j, toModSer5 (henselRootPSFrom 3 fA3 (t3P1_B3 j) (m0_3 j) (h0_3 j) (h1_3 j)) = t3P1_s5 j)
    (pU2 qU2 : PowerSeries ℤ_[7])
    (hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0)
    (hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0)
    (hpU2_M2 : toModSerN 2 pU2 = p1_pU2_2) (hqU2_M2 : toModSerN 2 qU2 = p1_qU2_2) (mm : ℤ_[7]) :
    let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P1_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : Fin 3 → ℤ_[7] := fun j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P1_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
    mod5To49 (PadicInt.toZModPow 5 ((4 : ℤ_[7]) * (
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P1 mm))) +
      log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) -
      h7LocQ7 (ptDiv0Q7 .P1 mm) baseOffsetQ7 -
      h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P2) -
      2 * h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P3) +
      2 * h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P4) -
      2 * h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P5) -
      h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P6) +
      h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .V1) -
      h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .V3) +
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P1 mm) ⟨tinyDiv [(t3P1_B3 j, mB3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P1 mm) ⟨tinyDiv [(t2P1_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩))) =
    4 * p1H2_49 (mod5To49 (PadicInt.toZModPow 5 mm)) := by
  intro mB2 mB3
  have hm3 : ∀ j : Fin 3, mod5To49 (PadicInt.toZModPow 5 (mB3 j)) =
      henselM49 (t3P1_m4 j) (t3P1_s5 j) (mod5To49 (PadicInt.toZModPow 5 mm)) := fun j =>
    mod5To49_hensel_root 3 (t3P1_B3 j) fA3 (m0_3 j) (h0_3 j) (h1_3 j) (t3P1_m4 j) (t3P1_s5 j) (hm4_3 j) (hs5_3 j) mm
  have hm2 : ∀ j : Fin 3, mod5To49 (PadicInt.toZModPow 5 (mB2 j)) =
      henselM49 (t2P1_m4 j) (t2P1_s5 j) (mod5To49 (PadicInt.toZModPow 5 mm)) := fun j =>
    mod5To49_hensel_root 3 (t2P1_B3 j) fA2 (m0_2 j) (h0_2 j) (h1_2 j) (t2P1_m4 j) (t2P1_s5 j) (hm4_2 j) (hs5_2 j) mm
  simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, Fin.sum_univ_three,
    toZModPow5_trueGlobalQ2_disk, mod5To49_globalQ2Disk5,
    mod5To49_log7_unit_div_N2 hpU2_u hqU2_u hpU2_M2 hqU2_M2,
    toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To49_h7TinyBaseOffset5,
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .P2 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .P3 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .P4 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .P5 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .P6 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .V1 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P1 .V3 (by decide) (by decide),
    mod5To49_h7TinyBaseAlt5]
  rw [mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P1 (t3P1_B3 0) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P1 (t3P1_B3 1) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P1 (t3P1_B3 2) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P1 (t2P1_B3 0) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P1 (t2P1_B3 1) (by decide) (by decide),
    mod5To49_h7LocQ7_ptDiv0_tinyDiv1 .P1 (t2P1_B3 2) (by decide) (by decide),
    hm3 0, hm3 1, hm3 2, hm2 0, hm2 1, hm2 2]
  rw [show t3P1_B3 0 = .P2 from rfl, show t3P1_B3 1 = .V0 from rfl, show t3P1_B3 2 = .V1 from rfl,
    show t2P1_B3 0 = .P3 from rfl, show t2P1_B3 1 = .V0 from rfl, show t2P1_B3 2 = .V3 from rfl]
  unfold p1H2_49 p1Base49 p1Tiny49 p1Off49; ring

private lemma p1_S2_series
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P1_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P1_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P1_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P1_B3 j)))) ≠ 0)
    (pU2 qU2 : PowerSeries ℤ_[7])
    (hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0)
    (hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0) :
    let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P1_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P1_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
    let g2 : ℤ_[7] → ℤ_[7] := fun mm =>
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P1 mm))) +
      log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) -
      h7LocQ7 (ptDiv0Q7 .P1 mm) baseOffsetQ7 -
      h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P2) -
      2 * h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P3) +
      2 * h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P4) -
      2 * h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P5) -
      h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P6) +
      h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .V1) -
      h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .V3) +
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P1 mm) ⟨tinyDiv [(t3P1_B3 j, mB3 mm j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P1 mm) ⟨tinyDiv [(t2P1_B3 j, mB2 mm j, 0)], degDiv_tinyDiv _⟩
    let C2_0 : ℤ_[7] :=
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P1 0))) +
      log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) -
      h7LocQ7 (baseDiv0Q7 .P1) baseOffsetQ7 -
      h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P2) -
      2 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P3) +
      2 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P4) -
      2 * h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P5) -
      h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .P6) +
      h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .V1) -
      h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 .V3) +
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P1) ⟨tinyDiv [(t3P1_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P1) ⟨tinyDiv [(t2P1_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩
    Nonempty { S2 : QcSeries g2 // S2.c 0 = C2_0 } := by
  intro mB2 mB3 g2 C2_0
  let S_t3 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P1 mm) ⟨tinyDiv [(t3P1_B3 j, mB3 mm j, m0_3 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P1, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(t3P1_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P1 (t3P1_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_3 j)
      (henselRootPSFrom 3 fA3 (t3P1_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P1 (t3P1_B3 j) (by fin_cases j <;> decide) (m0_3 j))
  let S_t2 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P1 mm) ⟨tinyDiv [(t2P1_B3 j, mB2 mm j, m0_2 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P1, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(t2P1_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P1 (t2P1_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_2 j)
      (henselRootPSFrom 3 fA2 (t2P1_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P1 (t2P1_B3 j) (by fin_cases j <;> decide) (m0_2 j))
  let S2_var :=
    (((((((((((qcSeries_trueGlobalQ2_sub_base .P1).neg.add
      ((QcSeries.ofLog7UnitDiv pU2 qU2 hpU2_u hqU2_u).sub (QcSeries.const (log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])))))).sub
      (qcSeries_tiny_baseOffset_zero .P1)).sub
      (qcSeries_tiny_baseAlt_zero .P1 .P2 (by decide))).sub
      ((qcSeries_tiny_baseAlt_zero .P1 .P3 (by decide)).zsmul 2)).add
      ((qcSeries_tiny_baseAlt_zero .P1 .P4 (by decide)).zsmul 2)).sub
      ((qcSeries_tiny_baseAlt_zero .P1 .P5 (by decide)).zsmul 2)).sub
      (qcSeries_tiny_baseAlt_zero .P1 .P6 (by decide))).add
      (qcSeries_tiny_baseAlt_zero .P1 .V1 (by decide))).sub
      (qcSeries_tiny_baseAlt_zero .P1 .V3 (by decide))).add
      (QcSeries.fin3Sum _ S_t3)).sub (QcSeries.fin3Sum _ S_t2)
  let S2 : QcSeries g2 := ((QcSeries.const C2_0).add S2_var).cast (by
    funext mm; dsimp only [g2, C2_0]
    have hsO := h7LocQ7_ptDiv0_split_base_tiny .P1 mm baseOffsetQ7 (disjoint_ptDiv0Q7_baseOffsetQ7 .P1 0)
      (disjoint_tinyDiv1_baseOffsetQ7 .P1 mm 0)
    have hsB : ∀ (B : Disk11) (hB1 : B ≠ .P1) (hB0 : B ≠ .P0),
        h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 B) = h7LocQ7 (baseDiv0Q7 .P1) (baseAltQ7 B) +
        h7LocQ7 ⟨tinyDiv [(.P1, mm, 0)], degDiv_tinyDiv _⟩ (baseAltQ7 B) := fun B hB1 hB0 =>
      h7LocQ7_ptDiv0_split_base_tiny .P1 mm (baseAltQ7 B) (disjoint_ptDiv0Q7_baseAltQ7 .P1 B hB1.symm hB0 0)
        (disjoint_tinyDiv1_baseAltQ7 .P1 B hB1.symm mm 0)
    have hsT : ∀ (B : Disk11) (hB1 : B ≠ .P1) (hB0 : B ≠ .P0) (mB m0 : ℤ_[7]),
        h7LocQ7 (ptDiv0Q7 .P1 mm) ⟨tinyDiv [(B, mB, 0)], degDiv_tinyDiv _⟩ =
        h7LocQ7 (ptDiv0Q7 .P1 mm) ⟨tinyDiv [(B, mB, m0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 (baseDiv0Q7 .P1) ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 ⟨tinyDiv [(.P1, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ := fun B hB1 hB0 mB m0 =>
      h7LocQ7_ptDiv0_tiny_split_m0 .P1 B hB1 hB0 mm mB m0
    simp only [hsO,
      hsB .P2 (by decide) (by decide), hsB .P3 (by decide) (by decide), hsB .P4 (by decide) (by decide),
      hsB .P5 (by decide) (by decide), hsB .P6 (by decide) (by decide), hsB .V1 (by decide) (by decide),
      hsB .V3 (by decide) (by decide),
      Fin.sum_univ_three,
      hsT (t3P1_B3 0) (by decide) (by decide) (mB3 mm 0) (m0_3 0),
      hsT (t3P1_B3 1) (by decide) (by decide) (mB3 mm 1) (m0_3 1),
      hsT (t3P1_B3 2) (by decide) (by decide) (mB3 mm 2) (m0_3 2),
      hsT (t2P1_B3 0) (by decide) (by decide) (mB2 mm 0) (m0_2 0),
      hsT (t2P1_B3 1) (by decide) (by decide) (mB2 mm 1) (m0_2 1),
      hsT (t2P1_B3 2) (by decide) (by decide) (mB2 mm 2) (m0_2 2)]
    ring)
  refine ⟨⟨S2, ?_⟩⟩
  change C2_0 + S2_var.c 0 = C2_0
  have hvar0 : S2_var.c 0 = 0 := by
    rw [QcSeries.c0_eq_eval_zero]
    have htz : (⟨tinyDiv [(.P1, (0 : ℤ_[7]), 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 :=
      Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
    have htzB : ∀ (B : Disk11) (x : ℤ_[7]),
        (⟨tinyDiv [(B, x, x)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 := fun B x =>
      Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
    have hev0 : evalPS (7 * 0) (dvd_mul_right 7 0) pU2 = evalPS 0 (dvd_zero 7) pU2 ∧
        evalPS (7 * 0) (dvd_mul_right 7 0) qU2 = evalPS 0 (dvd_zero 7) qU2 := by simp [evalPS]
    simp only [htz, h7LocQ7_zero_left, sub_self, neg_zero, add_zero, sub_zero, zero_add, zero_mul, mul_zero,
      Fin.sum_univ_three, htzB, h7LocQ7_zero_right, hev0.1, hev0.2, mB2, mB3]
  rw [hvar0, add_zero]

theorem disk_P1_elim (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div T2_0 T3_0 : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2))
    (hT2_0 : IsChowWDiv 3 T2_0 (t2DenW (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2))
    (hT3_0 : IsChowWDiv 4 T3_0 (qcT3DenW (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P1 0).1 (diskParam .P1 0).2.1 (diskParam .P1 0).2.2))
    (hHess : qcHessPrim (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2 ≠ 0)
    (hDx : qfDx (diskParam .P1 m).1 (diskParam .P1 m).2.1 (diskParam .P1 m).2.2 ≠ 0)
    (h1 : qcH1 .P1 m T2_div hT2.deg = 0)
    (h2 : qcH2 .P1 m T2_div T3_div hT2.deg hT3.deg = 0) : False := by
  classical
  have hH1_49 := p1_H1_zero m hm T2_div hT2 hHess hDx h1
  rcases t2P1_cert with ⟨vA2, hM2, m0_2, h0_2, h1_2, hfA2_5, hm4_2, hs5_2, hfA20_rat, hdiv20_all, hT2_all⟩
  rcases t3P1_cert with ⟨vA3, hM3, m0_3, h0_3, h1_3, hfA3_5, hm4_3, hs5_3, hfA30_rat, hdiv30_all, hT3_all⟩
  let fA2 := chowMovingF 0 (t2PwPS .P1 0) vA2 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P1_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P1_b s)) hM2
  let fA3 := chowMovingF 0 (t3PwPS .P1 0) vA3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P1_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P1_b s)) hM3
  rcases toModSer5_coords .P1 with ⟨hx5, hy5, hz5⟩
  have hf2Q_5 : toModSer5 (Stage2.evalV 3 fA2 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = p1_f2Q_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P1_fA5 from funext hfA2_5, hx5, hy5, hz5]; decide +kernel
  have hf2P0_5 : toModSer5 (Stage2.evalV 3 fA2 1 0 0) = p1_f2P0_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P1_fA5 from funext hfA2_5, map_one, map_zero]; decide +kernel
  have hf3Q_5 : toModSer5 (Stage2.evalV 3 fA3 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = p1_f3Q_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA3 = t3P1_fA5 from funext hfA3_5, hx5, hy5, hz5]; decide +kernel
  have hf3P0_5 : toModSer5 (Stage2.evalV 3 fA3 1 0 0) = p1_f3P0_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA3 = t3P1_fA5 from funext hfA3_5, map_one, map_zero]; decide +kernel
  have hxmyz_5 : toModSer5 ((diskSpec .P1).xPS - (diskSpec .P1).yPS - (diskSpec .P1).zPS) = p1_xmyz_5 := by
    simp only [map_sub, hx5, hy5, hz5]; decide +kernel
  have hL1_5 : toModSer5 ((diskSpec .P1).xPS + (diskSpec .P1).yPS + (diskSpec .P1).zPS) = p1_l1_5 := by
    simp only [map_add, hx5, hy5, hz5]; decide +kernel
  rcases certify_divXPowPS_N (k := 5) (M := 2) (by omega) (by omega) _ p1_g5_Q6 p1_g5_Q6_eq (by decide) p1_g5_M7 p1_g5_M7_eq (by decide) with
    ⟨hg5_lt, hqG5_u, hqG5_M2, hqG5_c0, hg5_ev⟩
  rcases certify_divXPowPS_N (k := 4) (M := 3) (by omega) (by omega) _ p1_f4_Q5 p1_f4_Q5_eq (by decide) p1_f4_M7 p1_f4_M7_eq (by decide) with
    ⟨hf4_lt, hqF4_u, hqF4_M3, hqF4_c0, hf4_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p1_z_Q2 p1_z_Q2_eq (by decide) p1_z_M5 p1_z_M5_eq (by decide) with
    ⟨hz_lt, hqZ_u, hqZ_M4, hqZ_c0, hz_ev⟩
  let qG5 := divXPowPS 5 _ hg5_lt
  let qF4 := divXPowPS 4 _ hf4_lt
  let qZ := divXPowPS 1 _ hz_lt
  let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS
  let f2P0PS := Stage2.evalV 3 fA2 1 0 0
  let f3QPS := Stage2.evalV 3 fA3 (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS
  let f3P0PS := Stage2.evalV 3 fA3 1 0 0
  let xmyzPS := (diskSpec .P1).xPS - (diskSpec .P1).yPS - (diskSpec .P1).zPS
  let l1PS := (diskSpec .P1).xPS + (diskSpec .P1).yPS + (diskSpec .P1).zPS
  let pU2 := -(f3P0PS * f2QPS * qG5 * xmyzPS)
  let qU2 := f3QPS * f2P0PS * qF4 * qZ * l1PS
  have hpU2_M2 : toModSerN 2 pU2 = p1_pU2_2 := by
    dsimp only [pU2, f3P0PS, f2QPS, qG5, xmyzPS]
    simp only [map_neg, map_mul, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf3P0_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf2Q_5), hqG5_M2,
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hxmyz_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU2_M2 : toModSerN 2 qU2 = p1_qU2_2 := by
    dsimp only [qU2, f3QPS, f2P0PS, qF4, qZ, l1PS]
    simp only [map_mul, toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf3Q_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hf2P0_5),
      toModSerN_trunc_occ (by decide : 2 ≤ 3) hqF4_M3, toModSerN_trunc_occ (by decide : 2 ≤ 4) hqZ_M4,
      toModSerN_trunc_occ (by decide : 2 ≤ 5) (toModSerN5_of_toModSer5 hL1_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU2) = p1_pU2_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hpU2_M2
    rw [hc]; decide
  have hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU2) = p1_qU2_2.coeff 0 := congrArg (fun s : ModSerN 2 => s.coeff 0) hqU2_M2
    rw [hc]; decide
  let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P1_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
  let mB3 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P1_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
  let g2 : ℤ_[7] → ℤ_[7] := fun mm =>
    -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P1 mm))) +
    log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) -
    h7LocQ7 (ptDiv0Q7 .P1 mm) baseOffsetQ7 -
    h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P2) -
    2 * h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P3) +
    2 * h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P4) -
    2 * h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P5) -
    h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .P6) +
    h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .V1) -
    h7LocQ7 (ptDiv0Q7 .P1 mm) (baseAltQ7 .V3) +
    ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P1 mm) ⟨tinyDiv [(t3P1_B3 j, mB3 mm j, 0)], degDiv_tinyDiv _⟩ -
    ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P1 mm) ⟨tinyDiv [(t2P1_B3 j, mB2 mm j, 0)], degDiv_tinyDiv _⟩
  let g : ℤ_[7] → ℤ_[7] := fun mm => 4 * g2 mm
  rcases p1_S2_series fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3 pU2 qU2 hpU2_u hqU2_u with ⟨⟨S2, hS2_0⟩⟩
  let S : QcSeries g := (S2.zsmul 4).cast (by funext mm; change (4 : ℤ) • g2 mm = (4 : ℤ_[7]) * g2 mm; simp [zsmul_eq_mul])
  have hc0 : S.c 0 = 0 := by
    have hS0 : S.c 0 = (4 : ℤ_[7]) * S2.c 0 := by change (4 : ℤ) • S2.c 0 = _; simp [zsmul_eq_mul]
    rw [hS0, hS2_0]
    exact p1_c0_zero fA2 fA3 m0_2 m0_3 T2_0 T3_0 hT2_0 hT3_0 hfA20_rat hfA30_rat
      (hdiv20_all T2_0 hT2_0) (hdiv30_all T3_0 hT3_0) qG5 qF4 qZ hqG5_c0 hqF4_c0 hqZ_c0
  have hmod49 : ∀ mm : ℤ_[7], mod5To49 (PadicInt.toZModPow 5 (g mm)) = 4 * p1H2_49 (mod5To49 (PadicInt.toZModPow 5 mm)) := fun mm =>
    p1_g2_mod49 fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3 hm4_2 hs5_2 hm4_3 hs5_3 pU2 qU2 hpU2_u hqU2_u hpU2_M2 hqU2_M2 mm
  have hg_m : g m = 0 := by
    have hg2_m : g2 m = 0 :=
      p1_H2_zero m hm T2_div T3_div hT2 hT3 h2 fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3
        hf2Q_5 hf2P0_5 hf3Q_5 hf3P0_5 hxmyz_5 (hT2_all m hm T2_div hT2) (hT3_all m hm T3_div hT3)
        qG5 qF4 qZ hqG5_u hqF4_u hqZ_u (hg5_ev m) (hf4_ev m) (hz_ev m)
    change 4 * g2 m = 0; rw [hg2_m, mul_zero]
  have hgdiff : PadicInt.toZModPow 2 (g 1) - PadicInt.toZModPow 2 (g (-1)) = 7 * (2 * (5 : ZMod (7 ^ 2))) := by
    rw [← mod5To49_toZModPow5 (g 1), ← mod5To49_toZModPow5 (g (-1)), hmod49 1, hmod49 (-1)]
    have h1 : mod5To49 (PadicInt.toZModPow 5 (1 : ℤ_[7])) = 1 := by rw [map_one, map_one]
    have hm1 : mod5To49 (PadicInt.toZModPow 5 (-1 : ℤ_[7])) = -1 := by rw [map_neg, map_one, map_neg, map_one]
    rw [h1, hm1]; exact p1_g1_mod49
  let f1 : ℤ_[7] → ℤ_[7] := fun mm => if mm = m then 0 else 1
  exact occupied_elim_direct_mod49 f1 g g S hc0 (fun _ _ h => h.2) p1H1_49 (fun y => 4 * p1H2_49 y)
    (fun mm _ h0 => by
      have heq : mm = m := by by_contra hne; simp [f1, hne] at h0
      subst heq; exact hH1_49)
    (fun mm _ h0 => by rw [← hmod49 mm, h0, map_zero, map_zero])
    p1_uniq_mod49 5 (by decide) hgdiff m hm ⟨by simp [f1], hg_m⟩

end BdmtvSplitCartan13.Stage4

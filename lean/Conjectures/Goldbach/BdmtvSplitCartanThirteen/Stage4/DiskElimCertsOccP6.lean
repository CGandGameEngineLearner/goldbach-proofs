import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP6Mov

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied Residue Disk `P6`
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ### Secant-Line `tanRes` `secP6` (`P6`, `A=P4`, `S1=V1`, `S2=V2`) -/
private def secP6_Lsec5 : Stage2.V 1 ModSer5 := Stage2.linFormV1 ⟨10084, 3361, 12380, 15068, 10881⟩ ⟨3362, 16806, 0, 0, 0⟩ ⟨3361, 13447, 4427, 1739, 5926⟩
private def secP6_lsecP0_5 : ModSer5 := ⟨10084, 3361, 12380, 15068, 10881⟩
private def secP6_ltanA_5 : ModSer5 := ⟨16538, 16001, 10250, 16579, 7567⟩
private def secP6_s5_1 : ModSer5 := ⟨0, 11266, 9031, 12494, 2555⟩
private def secP6_s5_2 : ModSer5 := ⟨0, 13633, 1232, 2314, 12404⟩
private lemma secP6_hLsec5 (e : Stage2.ReducedMon 1) :
    toModSer5 (secLineV1 (PowerSeries.C (diskSpec .P4).x0) (PowerSeries.C (diskSpec .P4).y0)
      (PowerSeries.C (diskSpec .P4).z0) (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS e) = secP6_Lsec5 e := by
  rcases toModSer5_coords .P6 with ⟨hx, hy, hz⟩
  have hA : toModSer5 (PowerSeries.C (diskSpec .P4).x0) = ModSer5.ofConst (diskX5 .P4).c0 ∧ toModSer5 (PowerSeries.C (diskSpec .P4).y0) = ModSer5.ofConst (diskY5 .P4).c0 ∧ toModSer5 (PowerSeries.C (diskSpec .P4).z0) = ModSer5.ofConst (diskZ5 .P4).c0 := by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P4).1
      change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P4).coeff0_coords.1] at h0
      apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
    · have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P4).2.1
      change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P4).coeff0_coords.2.1] at h0
      apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
    · have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P4).2.2
      change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P4).coeff0_coords.2.2] at h0
      apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  unfold secLineV1 secP6_Lsec5
  rw [show toModSer5 (Stage2.linFormV1 _ _ _ e) = Stage2.linFormV1 (toModSer5 _) (toModSer5 _) (toModSer5 _) e from congrFun (mapV_linFormV1 toModSer5 _ _ _) e]
  simp only [map_sub, map_mul, hA.1, hA.2.1, hA.2.2, hx, hy, hz]; revert e; decide +kernel
private lemma secP6_hlsecP0 :
    toModSer5 ((PowerSeries.C (diskSpec .P4).y0) * (diskSpec .P6).zPS - (PowerSeries.C (diskSpec .P4).z0) * (diskSpec .P6).yPS) = secP6_lsecP0_5 := by
  rcases toModSer5_coords .P6 with ⟨_, hy, hz⟩
  have hyA : toModSer5 (PowerSeries.C (diskSpec .P4).y0) = ModSer5.ofConst (diskY5 .P4).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P4).2.1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P4).coeff0_coords.2.1] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  have hzA : toModSer5 (PowerSeries.C (diskSpec .P4).z0) = ModSer5.ofConst (diskZ5 .P4).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P4).2.2
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P4).coeff0_coords.2.2] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  simp only [map_sub, map_mul, hyA, hzA, hy, hz]; decide +kernel
private lemma secP6_hltanA :
    toModSer5 ((PowerSeries.C (diskSpec .P4).x0) * qfDx (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS +
      (PowerSeries.C (diskSpec .P4).y0) * qfDy (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS +
      (PowerSeries.C (diskSpec .P4).z0) * qfDz (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) = secP6_ltanA_5 := by
  rcases toModSer5_coords .P6 with ⟨hx, hy, hz⟩
  have hxA : toModSer5 (PowerSeries.C (diskSpec .P4).x0) = ModSer5.ofConst (diskX5 .P4).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P4).1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P4).coeff0_coords.1] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  have hyA : toModSer5 (PowerSeries.C (diskSpec .P4).y0) = ModSer5.ofConst (diskY5 .P4).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P4).2.1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P4).coeff0_coords.2.1] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  have hzA : toModSer5 (PowerSeries.C (diskSpec .P4).z0) = ModSer5.ofConst (diskZ5 .P4).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P4).2.2
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P4).coeff0_coords.2.2] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  simp only [qfDx, qfDy, qfDz, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hxA, hyA, hzA, hx, hy, hz]; decide +kernel
private theorem secP6_cert :
    let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P4).x0) (PowerSeries.C (diskSpec .P4).y0) (PowerSeries.C (diskSpec .P4).z0) (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
    ∃ (m0_1 m0_2 : ℤ_[7])
      (h0_1 : evalPS (7 * m0_1) (dvd_mul_right 7 m0_1) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .V1) = 0)
      (h1_1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_1 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .V1))) ≠ 0)
      (h0_2 : evalPS (7 * m0_2) (dvd_mul_right 7 m0_2) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .V2) = 0)
      (h1_2 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_2 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .V2))) ≠ 0),
      PadicInt.toZModPow 4 m0_1 = (1630 : ZMod (7 ^ 4)) ∧
      PadicInt.toZModPow 4 m0_2 = (1838 : ZMod (7 ^ 4)) ∧
      toModSer5 (henselRootPSFrom 1 LsecPS .V1 m0_1 h0_1 h1_1) = secP6_s5_1 ∧
      toModSer5 (henselRootPSFrom 1 LsecPS .V2 m0_2 h0_2 h1_2) = secP6_s5_2 ∧
      ∀ (m : ℤ_[7]),
        (qcHessPrim (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2 : ℚ_[7]) ≠ 0 →
        (qfDx (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2 : ℚ_[7]) ≠ 0 →
        let m1 := m0_1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .V1 m0_1 h0_1 h1_1)
        let m2 := m0_2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .V2 m0_2 h0_2 h1_2)
        let p := diskParam .P6 m
        let lsecP0m := (diskSpec .P4).y0 * p.2.2 - (diskSpec .P4).z0 * p.2.1
        let ltanAm := (diskSpec .P4).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P4).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P4).z0 * qfDz p.1 p.2.1 p.2.2
        PadicInt.toZMod lsecP0m ≠ 0 ∧ PadicInt.toZMod ltanAm ≠ 0 ∧
        PadicInt.toZModPow 5 lsecP0m = evalModSer5AtSevenMul secP6_lsecP0_5 (PadicInt.toZModPow 5 m) ∧
        PadicInt.toZModPow 5 ltanAm = evalModSer5AtSevenMul secP6_ltanA_5 (PadicInt.toZModPow 5 m) ∧
        mod5To4 (PadicInt.toZModPow 5 m1) = mod5To4 (henselM5 1630 secP6_s5_1 (PadicInt.toZModPow 5 m)) ∧
        mod5To4 (PadicInt.toZModPow 5 m2) = mod5To4 (henselM5 1838 secP6_s5_2 (PadicInt.toZModPow 5 m)) ∧
        Disjoint (ptDiv0Q7 .P6 m).1.support (subD0Q7 2 (tanResDivQ7 .P6 m) (degDiv_tanResDivQ7 .P6 m)).1.support ∧
        h7LocQ7 (ptDiv0Q7 .P6 m) (subD0Q7 2 (tanResDivQ7 .P6 m) (degDiv_tanResDivQ7 .P6 m)) =
          log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) / (ltanAm : ℚ_[7]) ^ 2) /
                (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (lsecP0m : ℚ_[7]) ^ 2)) +
          2 * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .P4) +
          2 * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .V1) + 2 * h7LocQ7 (ptDiv0Q7 .P6 m) ⟨tinyDiv [(.V1, m1, 0)], degDiv_tinyDiv _⟩ +
          2 * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .V2) + 2 * h7LocQ7 (ptDiv0Q7 .P6 m) ⟨tinyDiv [(.V2, m2, 0)], degDiv_tinyDiv _⟩ +
          h7LocQ7 (ptDiv0Q7 .P6 m) baseOffsetQ7 :=
  secant_tanRes_cert .P6 .P4 .V1 .V2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    secP6_Lsec5 secP6_hLsec5 secP6_lsecP0_5 secP6_ltanA_5 secP6_hlsecP0 secP6_hltanA
    (by decide) (by decide) (by dsimp only [diskSpec]; decide +kernel)
    1630 1838 secP6_s5_1 secP6_s5_2 rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p6_f20Z : Stage2.V 3 ℤ := mkV3 3 6 (-18) (-9) 6 3 0 0 (-12) 21
private def p6_f30Z : Stage2.V 3 ℤ := mkV3 3 9 (-9) (-15) (-12) 3 3 15 0 3

private lemma p6_fA20_divHom (fA2 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P6_B3 j)) = 0)
    (hfA20_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P6_fA0Q)
    (h20_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P6_fA0Q ≠ 0) :
    Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P6_fA0Q) h20_ne =
      RLineF ℚ_[7] 0 + (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V0 (m0_2 1))) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V2 (m0_2 2))) 1 := by
  have h2f : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) p6_f20Z) =
      (2 : ℚ_[7]) • Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P6_fA0Q := by
    funext e; simp only [Pi.smul_apply, smul_eq_mul, Stage2.mapV, eq_intCast]
    have hq : ((p6_f20Z e : ℤ) : ℚ) = 2 * t2P6_fA0Q e := by revert e; decide +kernel
    simpa using congrArg (Rat.castHom ℚ_[7]) hq
  have hfZ_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) p6_f20Z) ≠ 0 := by
    rw [h2f]; exact smul_ne_zero (by norm_num) h20_ne
  have hdiv_eq : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P6_fA0Q) h20_ne =
      Stage2.divHom 3 _ hfZ_ne := by
    have hs := Stage2.divHom_smul 3 (c := (2 : ℚ_[7])) (by norm_num) h20_ne
    rw [← hs]; congr 1; exact h2f.symm
  rw [hdiv_eq]
  have hR0 : RLineF ℚ_[7] 0 ≤ Stage2.divHom 3 _ hfZ_ne := by
    have hm := RLine_mul_eq_of_int 0 p6_f20Z 1 (by decide) (mkV3 0 3 (-3) (-3) 0 0 0 0 (-3) 6) (by decide +kernel)
    have h := mem_homSpace_occ [0] (by decide) [] (by decide) p6_f20Z
      (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact hm) (fun _ h _ => by simp at h)
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h hfZ_ne
  have hP1 : (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 ≤ Stage2.divHom 3 _ hfZ_ne :=
    pt_le_divHom_truncN_d .P1 2 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 p6_f20Z hfZ_ne (by decide +kernel)
  have hP2 : (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 ≤ Stage2.divHom 3 _ hfZ_ne :=
    pt_le_divHom_truncN_d .P2 3 (by omega) 1 (TruncSerQ.lin 5 1) wQ5_P2 toTruncSerQ7_P2_5 p6_f20Z hfZ_ne (by decide +kernel)
  have hP4 : (1 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 ≤ Stage2.divHom 3 _ hfZ_ne :=
    pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) p6_f20Z hfZ_ne (by decide)
  have hP5 : (1 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 ≤ Stage2.divHom 3 _ hfZ_ne :=
    pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) p6_f20Z hfZ_ne (by decide)
  have hV : ∀ (j : Fin 3), Finsupp.single (Stage2.ptPlace (diskParamPt (t2P6_B3 j) (m0_2 j))) (1 : ℤ) ≤ Stage2.divHom 3 _ hfZ_ne := fun j => by
    have hpos : (0 : ℤ) < Stage2.divHom 3 _ hfZ_ne (Stage2.ptPlace (diskParamPt (t2P6_B3 j) (m0_2 j))) := by
      unfold diskParamPt; rw [Stage2.divHom_ptPlace_pos_iff, h2f, Stage2.evalV_smul, ← hfA20_rat]
      have hev : Stage2.evalV 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2))
          (algebraMap ℤ_[7] ℚ_[7] (diskParam (t2P6_B3 j) (m0_2 j)).1)
          (algebraMap ℤ_[7] ℚ_[7] (diskParam (t2P6_B3 j) (m0_2 j)).2.1)
          (algebraMap ℤ_[7] ℚ_[7] (diskParam (t2P6_B3 j) (m0_2 j)).2.2) = 0 := by
        rw [← Stage2.mapV_evalV]
        have h := h0_2 j; unfold evalV_PS at h; rw [Stage2.mapV_evalV] at h
        have hC : Stage2.mapV 3 (evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)))
            (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 PowerSeries.constantCoeff fA2)) =
            Stage2.mapV 3 PowerSeries.constantCoeff fA2 := by funext e; simp [Stage2.mapV, evalPS_C]
        rw [hC] at h
        have h' : Stage2.evalV 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2)
            (diskParam (t2P6_B3 j) (m0_2 j)).1 (diskParam (t2P6_B3 j) (m0_2 j)).2.1 (diskParam (t2P6_B3 j) (m0_2 j)).2.2 = 0 := h
        rw [h', map_zero]
      change (2 : ℚ_[7]) * Stage2.evalV 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2))
          (algebraMap ℤ_[7] ℚ_[7] (diskParam (t2P6_B3 j) (m0_2 j)).1)
          (algebraMap ℤ_[7] ℚ_[7] (diskParam (t2P6_B3 j) (m0_2 j)).2.1)
          (algebraMap ℤ_[7] ℚ_[7] (diskParam (t2P6_B3 j) (m0_2 j)).2.2) = 0
      rw [hev, mul_zero]
    intro v; by_cases hv : v = Stage2.ptPlace (diskParamPt (t2P6_B3 j) (m0_2 j))
    · subst hv; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hv]; exact Stage2.divHom_nonneg 3 _ hfZ_ne v
  have hV0 : Finsupp.single (Stage2.ptPlace (diskParamPt .V0 (m0_2 1))) (1 : ℤ) ≤ Stage2.divHom 3 _ hfZ_ne := hV 1
  have hV2 : Finsupp.single (Stage2.ptPlace (diskParamPt .V2 (m0_2 2))) (1 : ℤ) ≤ Stage2.divHom 3 _ hfZ_ne := hV 2
  have hle : RLineF ℚ_[7] 0 + (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V0 (m0_2 1))) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V2 (m0_2 2))) 1 ≤ Stage2.divHom 3 _ hfZ_ne := by
    intro v
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hnot : ∀ (B : Disk11) (x : ℤ_[7]), RLineF ℚ_[7] 0 (Stage2.ptPlace (diskParamPt B x)) = 0 := fun B x => by
      simpa using Finsupp.notMem_support_iff.mp (notMem_R_eff_pt [0] ([] : List (Disk11 × ℤ)) B x (by simp))
    by_cases h1 : v = Stage2.ptPlace (diskParamPt .P1 0)
    · subst h1; have h := hP1 (Stage2.ptPlace (diskParamPt .P1 0))
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      simp only [hnot .P1 0, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P1 0) ≠ Stage2.ptPlace (diskParamPt .P2 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P1 0) ≠ Stage2.ptPlace (diskParamPt .P4 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P1 0) ≠ Stage2.ptPlace (diskParamPt .P5 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P1 0) ≠ Stage2.ptPlace (diskParamPt .V0 (m0_2 1)) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P1 0) ≠ Stage2.ptPlace (diskParamPt .V2 (m0_2 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases h2 : v = Stage2.ptPlace (diskParamPt .P2 0)
    · subst h2; have h := hP2 (Stage2.ptPlace (diskParamPt .P2 0))
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      simp only [hnot .P2 0, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .P4 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .P5 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .V0 (m0_2 1)) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .V2 (m0_2 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases h4 : v = Stage2.ptPlace (diskParamPt .P4 0)
    · subst h4; have h := hP4 (Stage2.ptPlace (diskParamPt .P4 0))
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      simp only [hnot .P4 0, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P4 0) ≠ Stage2.ptPlace (diskParamPt .P5 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P4 0) ≠ Stage2.ptPlace (diskParamPt .V0 (m0_2 1)) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P4 0) ≠ Stage2.ptPlace (diskParamPt .V2 (m0_2 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases h5 : v = Stage2.ptPlace (diskParamPt .P5 0)
    · subst h5; have h := hP5 (Stage2.ptPlace (diskParamPt .P5 0))
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      simp only [hnot .P5 0, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h4,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P5 0) ≠ Stage2.ptPlace (diskParamPt .V0 (m0_2 1)) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P5 0) ≠ Stage2.ptPlace (diskParamPt .V2 (m0_2 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases hv0 : v = Stage2.ptPlace (diskParamPt .V0 (m0_2 1))
    · subst hv0; have h := hV0 (Stage2.ptPlace (diskParamPt .V0 (m0_2 1)))
      simp only [Finsupp.single_eq_same] at h
      simp only [hnot .V0 (m0_2 1), Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h4, Finsupp.single_eq_of_ne h5,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V0 (m0_2 1)) ≠ Stage2.ptPlace (diskParamPt .V2 (m0_2 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases hv2 : v = Stage2.ptPlace (diskParamPt .V2 (m0_2 2))
    · subst hv2; have h := hV2 (Stage2.ptPlace (diskParamPt .V2 (m0_2 2)))
      simp only [Finsupp.single_eq_same] at h
      simp only [hnot .V2 (m0_2 2), Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h4, Finsupp.single_eq_of_ne h5, Finsupp.single_eq_of_ne hv0]; omega
    · simp only [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h4,
        Finsupp.single_eq_of_ne h5, Finsupp.single_eq_of_ne hv0, Finsupp.single_eq_of_ne hv2, mul_zero, add_zero]
      exact hR0 v
  exact (Stage2.eq_of_le_of_degDiv_eq hle (by
    simp only [RLineF, map_add, map_sub, map_zsmul, Stage2.degDiv_single, Stage2.placeDeg_ptPlace, Stage2.degDiv_divHom, smul_eq_mul]; norm_num)).symm

private lemma p6_fA30_divHom (fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_3 : Fin 3 → ℤ_[7])
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P6_B3 j)) = 0)
    (hfA30_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P6_fA0Q)
    (h30_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P6_fA0Q ≠ 0) :
    Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P6_fA0Q) h30_ne =
      RLineF ℚ_[7] 0 + Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
      (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P6 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V0 (m0_3 1))) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V1 (m0_3 2))) 1 := by
  have h1f : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) p6_f30Z) =
      Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P6_fA0Q := by
    funext e; simp only [Stage2.mapV, eq_intCast]
    have hq : ((p6_f30Z e : ℤ) : ℚ) = t3P6_fA0Q e := by revert e; decide +kernel
    simpa using congrArg (Rat.castHom ℚ_[7]) hq
  have hfZ_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) p6_f30Z) ≠ 0 := h1f.symm ▸ h30_ne
  have hdiv_eq : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P6_fA0Q) h30_ne =
      Stage2.divHom 3 _ hfZ_ne := by congr 1; exact h1f.symm
  rw [hdiv_eq]
  have hR0 : RLineF ℚ_[7] 0 ≤ Stage2.divHom 3 _ hfZ_ne := by
    have hm := RLine_mul_eq_of_int 0 p6_f30Z 1 (by decide) (mkV3 0 3 0 (-3) (-6) 0 0 3 3 0) (by decide +kernel)
    have h := mem_homSpace_occ [0] (by decide) [] (by decide) p6_f30Z
      (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact hm) (fun _ h _ => by simp at h)
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h hfZ_ne
  have hP2 : (1 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 ≤ Stage2.divHom 3 _ hfZ_ne :=
    pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) p6_f30Z hfZ_ne (by decide)
  have hP3 : (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 ≤ Stage2.divHom 3 _ hfZ_ne :=
    pt_le_divHom_P3_k 3 (by omega) p6_f30Z hfZ_ne (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
  have hP4 : (1 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 ≤ Stage2.divHom 3 _ hfZ_ne :=
    pt_le_divHom_k1_int .P4 1 1 1 1 (by simpa using rat_coords_P4) p6_f30Z hfZ_ne (by decide)
  have hP5 : (1 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 ≤ Stage2.divHom 3 _ hfZ_ne :=
    pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) p6_f30Z hfZ_ne (by decide)
  have hP6 : (1 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P6 0)) 1 ≤ Stage2.divHom 3 _ hfZ_ne :=
    pt_le_divHom_k1_int .P6 5 3 2 5 (by norm_num [rat_coords_P6]) p6_f30Z hfZ_ne (by decide)
  have hV : ∀ (j : Fin 3), Finsupp.single (Stage2.ptPlace (diskParamPt (t3P6_B3 j) (m0_3 j))) (1 : ℤ) ≤ Stage2.divHom 3 _ hfZ_ne := fun j => by
    have hpos : (0 : ℤ) < Stage2.divHom 3 _ hfZ_ne (Stage2.ptPlace (diskParamPt (t3P6_B3 j) (m0_3 j))) := by
      unfold diskParamPt; rw [Stage2.divHom_ptPlace_pos_iff, h1f, ← hfA30_rat]
      change Stage2.evalV 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3))
        (algebraMap ℤ_[7] ℚ_[7] (diskParam (t3P6_B3 j) (m0_3 j)).1)
        (algebraMap ℤ_[7] ℚ_[7] (diskParam (t3P6_B3 j) (m0_3 j)).2.1)
        (algebraMap ℤ_[7] ℚ_[7] (diskParam (t3P6_B3 j) (m0_3 j)).2.2) = 0
      rw [← Stage2.mapV_evalV]
      have h := h0_3 j; unfold evalV_PS at h; rw [Stage2.mapV_evalV] at h
      have hC : Stage2.mapV 3 (evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)))
          (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 PowerSeries.constantCoeff fA3)) =
          Stage2.mapV 3 PowerSeries.constantCoeff fA3 := by funext e; simp [Stage2.mapV, evalPS_C]
      rw [hC] at h
      have h' : Stage2.evalV 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3)
          (diskParam (t3P6_B3 j) (m0_3 j)).1 (diskParam (t3P6_B3 j) (m0_3 j)).2.1 (diskParam (t3P6_B3 j) (m0_3 j)).2.2 = 0 := h
      rw [h', map_zero]
    intro v; by_cases hv : v = Stage2.ptPlace (diskParamPt (t3P6_B3 j) (m0_3 j))
    · subst hv; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hv]; exact Stage2.divHom_nonneg 3 _ hfZ_ne v
  have hV0 : Finsupp.single (Stage2.ptPlace (diskParamPt .V0 (m0_3 1))) (1 : ℤ) ≤ Stage2.divHom 3 _ hfZ_ne := hV 1
  have hV1 : Finsupp.single (Stage2.ptPlace (diskParamPt .V1 (m0_3 2))) (1 : ℤ) ≤ Stage2.divHom 3 _ hfZ_ne := hV 2
  have hle : RLineF ℚ_[7] 0 + Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
      (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P6 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V0 (m0_3 1))) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V1 (m0_3 2))) 1 ≤ Stage2.divHom 3 _ hfZ_ne := by
    intro v
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hnot : ∀ (B : Disk11) (x : ℤ_[7]), RLineF ℚ_[7] 0 (Stage2.ptPlace (diskParamPt B x)) = 0 := fun B x => by
      simpa using Finsupp.notMem_support_iff.mp (notMem_R_eff_pt [0] ([] : List (Disk11 × ℤ)) B x (by simp))
    by_cases h2 : v = Stage2.ptPlace (diskParamPt .P2 0)
    · subst h2; have h := hP2 (Stage2.ptPlace (diskParamPt .P2 0))
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      simp only [hnot .P2 0, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .P3 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .P4 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .P5 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .P6 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .V0 (m0_3 1)) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .V1 (m0_3 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases h3 : v = Stage2.ptPlace (diskParamPt .P3 0)
    · subst h3; have h := hP3 (Stage2.ptPlace (diskParamPt .P3 0))
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      simp only [hnot .P3 0, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h2,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P3 0) ≠ Stage2.ptPlace (diskParamPt .P4 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P3 0) ≠ Stage2.ptPlace (diskParamPt .P5 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P3 0) ≠ Stage2.ptPlace (diskParamPt .P6 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P3 0) ≠ Stage2.ptPlace (diskParamPt .V0 (m0_3 1)) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P3 0) ≠ Stage2.ptPlace (diskParamPt .V1 (m0_3 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases h4 : v = Stage2.ptPlace (diskParamPt .P4 0)
    · subst h4; have h := hP4 (Stage2.ptPlace (diskParamPt .P4 0))
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      simp only [hnot .P4 0, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P4 0) ≠ Stage2.ptPlace (diskParamPt .P5 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P4 0) ≠ Stage2.ptPlace (diskParamPt .P6 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P4 0) ≠ Stage2.ptPlace (diskParamPt .V0 (m0_3 1)) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P4 0) ≠ Stage2.ptPlace (diskParamPt .V1 (m0_3 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases h5 : v = Stage2.ptPlace (diskParamPt .P5 0)
    · subst h5; have h := hP5 (Stage2.ptPlace (diskParamPt .P5 0))
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      simp only [hnot .P5 0, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P5 0) ≠ Stage2.ptPlace (diskParamPt .P6 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P5 0) ≠ Stage2.ptPlace (diskParamPt .V0 (m0_3 1)) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P5 0) ≠ Stage2.ptPlace (diskParamPt .V1 (m0_3 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases h6 : v = Stage2.ptPlace (diskParamPt .P6 0)
    · subst h6; have h := hP6 (Stage2.ptPlace (diskParamPt .P6 0))
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      simp only [hnot .P6 0, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4, Finsupp.single_eq_of_ne h5,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P6 0) ≠ Stage2.ptPlace (diskParamPt .V0 (m0_3 1)) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P6 0) ≠ Stage2.ptPlace (diskParamPt .V1 (m0_3 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases hv0 : v = Stage2.ptPlace (diskParamPt .V0 (m0_3 1))
    · subst hv0; have h := hV0 (Stage2.ptPlace (diskParamPt .V0 (m0_3 1)))
      simp only [Finsupp.single_eq_same] at h
      simp only [hnot .V0 (m0_3 1), Finsupp.single_eq_same, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4, Finsupp.single_eq_of_ne h5, Finsupp.single_eq_of_ne h6,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V0 (m0_3 1)) ≠ Stage2.ptPlace (diskParamPt .V1 (m0_3 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases hv1 : v = Stage2.ptPlace (diskParamPt .V1 (m0_3 2))
    · subst hv1; have h := hV1 (Stage2.ptPlace (diskParamPt .V1 (m0_3 2)))
      simp only [Finsupp.single_eq_same] at h
      simp only [hnot .V1 (m0_3 2), Finsupp.single_eq_same, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4, Finsupp.single_eq_of_ne h5, Finsupp.single_eq_of_ne h6, Finsupp.single_eq_of_ne hv0]; omega
    · simp only [Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4,
        Finsupp.single_eq_of_ne h5, Finsupp.single_eq_of_ne h6, Finsupp.single_eq_of_ne hv0, Finsupp.single_eq_of_ne hv1, mul_zero, add_zero]
      exact hR0 v
  exact (Stage2.eq_of_le_of_degDiv_eq hle (by
    simp only [RLineF, map_add, map_sub, map_zsmul, Stage2.degDiv_single, Stage2.placeDeg_ptPlace, Stage2.degDiv_divHom, smul_eq_mul]; norm_num)).symm

private lemma p6_uConst_lead
    (h30 : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P6_fA0Q ≠ 0)
    (h20 : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P6_fA0Q ≠ 0)
    (hZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 ≠ 0)
    (hY2 : Stage2.mapV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 ≠ 0)
    (hXmZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0)
    (hXmYmZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 ≠ 0) :
    let u :=
      (Stage2.toFuncFieldUnit 3 _ h30) ^ (1 : ℤ) *
      (Stage2.toFuncFieldUnit 3 _ h20) ^ (-1 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hZ) ^ (3 : ℤ) *
      (Stage2.toFuncFieldUnit 2 _ hY2) ^ (-2 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hXmZ) ^ (2 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hXmYmZ) ^ (-1 : ℤ)
    Disjoint (Stage2.divFuncRaw u).support (baseDiv0Q7 .P6).1.support ∧
    h7LocQ7 (baseDiv0Q7 .P6) (Stage2.divFunc u) = log7 ((-81 : ℚ_[7]) / 2) := by
  intro u
  have hzP6 : ∀ j : Fin 2, j.1 < 0 → (TruncSerQ.lin 2 ((2 : ℚ) / 5)).coeff j = 0 := by decide
  have hzP6r : (TruncSerQ.lin 2 ((2 : ℚ) / 5)).coeff ⟨0, by decide⟩ = ((2 : ℚ) / 5) := by simp [TruncSerQ.lin]
  have h30_P6 := hasLeadAt_of_truncQ .P6 1 wQ2_P6 (TruncSerQ.lin 2 ((2 : ℚ) / 5)) toTruncSerQ7_P6_2 0 (by decide) ((2 : ℚ) / 5) (by norm_num) hzP6 hzP6r t3P6_fA0Q h30 1 (by decide) (-1458 / 125) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h20_P6 := hasLeadAt_of_truncQ .P6 1 wQ2_P6 (TruncSerQ.lin 2 ((2 : ℚ) / 5)) toTruncSerQ7_P6_2 0 (by decide) ((2 : ℚ) / 5) (by norm_num) hzP6 hzP6r t2P6_fA0Q h20 0 (by decide) (-108 / 125) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hZ_P6 := hasLeadAt_of_truncQ .P6 1 wQ2_P6 (TruncSerQ.lin 2 ((2 : ℚ) / 5)) toTruncSerQ7_P6_2 0 (by decide) ((2 : ℚ) / 5) (by norm_num) hzP6 hzP6r certLineZ_V1 hZ 0 (by decide) (2 / 5) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hY2_P6 := hasLeadAt_of_truncQ .P6 1 wQ2_P6 (TruncSerQ.lin 2 ((2 : ℚ) / 5)) toTruncSerQ7_P6_2 0 (by decide) ((2 : ℚ) / 5) (by norm_num) hzP6 hzP6r certConicY2mXZ_V2 hY2 0 (by decide) (-1 / 25) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmZ_P6 := hasLeadAt_of_truncQ .P6 1 wQ2_P6 (TruncSerQ.lin 2 ((2 : ℚ) / 5)) toTruncSerQ7_P6_2 0 (by decide) ((2 : ℚ) / 5) (by norm_num) hzP6 hzP6r certLineXmZ_V1 hXmZ 0 (by decide) (3 / 5) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmYmZ_P6 := hasLeadAt_of_truncQ .P6 1 wQ2_P6 (TruncSerQ.lin 2 ((2 : ℚ) / 5)) toTruncSerQ7_P6_2 0 (by decide) ((2 : ℚ) / 5) (by norm_num) hzP6 hzP6r certLineXmYmZ_V1 hXmYmZ 1 (by decide) (-12 / 5) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hzP0 : ∀ j : Fin 4, j.1 < 2 → wQ4_P0.coeff j = 0 := by decide
  have hzP0r : wQ4_P0.coeff ⟨2, by decide⟩ = (1 : ℚ) := by decide
  have h30_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r t3P6_fA0Q h30 0 (by decide) 3 (by norm_num) (by decide +kernel) (by decide +kernel)
  have h20_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r t2P6_fA0Q h20 0 (by decide) (3 / 2) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineZ_V1 hZ 2 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hY2_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certConicY2mXZ_V2 hY2 3 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineXmZ_V1 hXmZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmYmZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineXmYmZ_V1 hXmYmZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have huP6 : HasLeadAt .P6 u 0 (-81 : ℚ_[7]) := by
    convert (((((h30_P6.zpow 1).mul (h20_P6.zpow (-1))).mul (hZ_P6.zpow 3)).mul (hY2_P6.zpow (-2))).mul (hXmZ_P6.zpow 2)).mul (hXmYmZ_P6.zpow (-1)) using 1
    · norm_num
    · simp only [zpow_neg, zpow_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one]; norm_num
  have huP0 : HasLeadAt .P0 u 0 (2 : ℚ_[7]) := by
    convert (((((h30_P0.zpow 1).mul (h20_P0.zpow (-1))).mul (hZ_P0.zpow 3)).mul (hY2_P0.zpow (-2))).mul (hXmZ_P0.zpow 2)).mul (hXmYmZ_P0.zpow (-1)) using 1
    · norm_num
    · simp only [zpow_neg, zpow_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one]; norm_num
  rcases h7LocQ7_baseDiv0_divFunc_of_hasLeadAt .P6 u (-81 : ℚ_[7]) (2 : ℚ_[7]) huP6 huP0 with ⟨hd, hl⟩
  exact ⟨hd, hl⟩

private def p6_xmyz_Q2 : TruncSerQ 2 := ⟨![0, ((-12 : ℚ) / 5)]⟩
private def p6_xmyz_M5 : ModSerN 5 := ⟨![0, 3359, 12380, 15068, 10881]⟩
private def p6_f3Q_Q2 : TruncSerQ 2 := ⟨![0, ((-2916 : ℚ) / 125)]⟩
private def p6_f3Q_M5 : ModSerN 5 := ⟨![0, 5086, 6291, 11569, 8793]⟩
private def p6_f2Q_5 : ModSer5 := ⟨12638, 5080, 11232, 8875, 9188⟩
private def p6_f2P0_5 : ModSer5 := ⟨8405, 4228, 14100, 9278, 12064⟩
private def p6_f3P0_5 : ModSer5 := ⟨3, 180, 6715, 5842, 866⟩
private def p6_g5_5 : ModSer5 := ⟨6061, 14243, 8866, 11802, 11690⟩
private def p6_f4_5 : ModSer5 := ⟨3980, 3309, 13568, 8597, 11717⟩
private def p6_xmz_5 : ModSer5 := ⟨3362, 16806, 0, 0, 0⟩
private def p6_z_5 : ModSer5 := ⟨13446, 1, 0, 0, 0⟩
private def p6_l1_5 : ModSer5 := ⟨2, 13448, 4427, 1739, 5926⟩
private def p6_l0_5 : ModSer5 := ⟨10086, 13450, 4427, 1739, 5926⟩
private def p6_pU1_3 : ModSerN 3 := ⟨![13015, 4680, 10044]⟩
private def p6_qU1_3 : ModSerN 3 := ⟨![4209, 9388, 4276]⟩
private def p6_pU2_3 : ModSerN 3 := ⟨![10673, 14303, 13440]⟩
private def p6_qU2_3 : ModSerN 3 := ⟨![3067, 14869, 5337]⟩

private lemma p6_xmyz_Q2_eq : toTruncSerQ7Hom 2 ((diskSpec .P6).xPS - (diskSpec .P6).yPS - (diskSpec .P6).zPS) = truncSerQToQ7 2 p6_xmyz_Q2 := by
  have h := toTruncSerQ7_P6_2
  rw [map_sub, map_sub, h.1, h.2.1, h.2.2, ← map_sub, ← map_sub]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel

private lemma p6_xmyz_M5_eq : toModSerN 5 ((diskSpec .P6).xPS - (diskSpec .P6).yPS - (diskSpec .P6).zPS) = p6_xmyz_M5 := by
  rcases toModSer5_coords .P6 with ⟨hx, hy, hz⟩
  rw [toModSerN5_of_toModSer5 (show toModSer5 ((diskSpec .P6).xPS - (diskSpec .P6).yPS - (diskSpec .P6).zPS) = diskX5 .P6 - diskY5 .P6 - diskZ5 .P6 by simp only [map_sub, hx, hy, hz])]
  apply modSerN_eq_of_coeff; decide +kernel


private def p6Base343 (B : Disk11) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  mod5To343 (h7BaseDiv0BaseAlt5 B .P6) + h7TinyBaseAlt343 B .P6 y

private def p6Base343_fast (B : Disk11) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  match B with
  | .P1 => 196 + 231 * y + 98 * y ^ 2
  | .P2 => 252 + 0 * y + 0 * y ^ 2
  | .P3 => 266 + 0 * y + 147 * y ^ 2
  | .P4 => 119 + 126 * y + 98 * y ^ 2
  | .P5 => 273 + 49 * y + 147 * y ^ 2
  | .V0 => 294 + 0 * y + 196 * y ^ 2
  | .V1 => 224 + 189 * y + 147 * y ^ 2
  | .V2 => 336 + 294 * y + 245 * y ^ 2
  | .V3 => 28 + 252 * y + 49 * y ^ 2
  | _ => 0

private def p6Tiny343 (B : Disk11) (y yB : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  h7TinyBaseAlt343 .P6 B yB - h7TinyBaseAlt343 .P0 B yB +
  49 * mod5To343 (bidiffMod4 .P6 B).r0.c0 * y * yB

private def p6Tiny343_fast (B : Disk11) (y yB : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  (match B with
  | .P2 => (168 * yB + 294 * yB ^ 2) - (329 * yB + 0 * yB ^ 2)
  | .P4 => (49 * yB + 49 * yB ^ 2) - (91 * yB + 245 * yB ^ 2)
  | .V0 => (273 * yB + 98 * yB ^ 2) - (14 * yB + 196 * yB ^ 2)
  | .V1 => (140 * yB + 0 * yB ^ 2) - (112 * yB + 196 * yB ^ 2)
  | .V2 => (35 * yB + 49 * yB ^ 2) - (224 * yB + 147 * yB ^ 2)
  | _ => 0) + 49 * mod5To343 (bidiffMod4 .P6 B).r0.c0 * y * yB

private def p6Off343 (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  mod5To343 (h7BaseDiv0BaseOffset5 .P6) + h7TinyBaseOffset343 .P6 y

private def p6Off343_fast (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  42 + 77 * y + 294 * y ^ 2

private lemma p6Off343_eq (y : ZMod (7 ^ 3)) : p6Off343 y = p6Off343_fast y := by
  unfold p6Off343 p6Off343_fast
  rw [eq_quad343_occ (h7TinyBaseOffset343_quad_occ .P6) 77 294 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseOffset5 .P6) = 42 := by decide +kernel
  rw [hb]; ring

private lemma p6Base343_P1 (y : ZMod (7 ^ 3)) : p6Base343 .P1 y = p6Base343_fast .P1 y := by
  unfold p6Base343 p6Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P1 .P6) 231 98 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .P1 .P6) = 196 := by decide +kernel
  rw [hb]; ring

private lemma p6Base343_P2 (y : ZMod (7 ^ 3)) : p6Base343 .P2 y = p6Base343_fast .P2 y := by
  unfold p6Base343 p6Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P2 .P6) 0 0 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .P2 .P6) = 252 := by decide +kernel
  rw [hb]; ring

private lemma p6Base343_P4 (y : ZMod (7 ^ 3)) : p6Base343 .P4 y = p6Base343_fast .P4 y := by
  unfold p6Base343 p6Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P4 .P6) 126 98 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .P4 .P6) = 119 := by decide +kernel
  rw [hb]; ring

private lemma p6Base343_P5 (y : ZMod (7 ^ 3)) : p6Base343 .P5 y = p6Base343_fast .P5 y := by
  unfold p6Base343 p6Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P5 .P6) 49 147 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .P5 .P6) = 273 := by decide +kernel
  rw [hb]; ring

private lemma p6Base343_V0 (y : ZMod (7 ^ 3)) : p6Base343 .V0 y = p6Base343_fast .V0 y := by
  unfold p6Base343 p6Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .V0 .P6) 0 196 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .V0 .P6) = 294 := by decide +kernel
  rw [hb]; ring

private lemma p6Base343_V1 (y : ZMod (7 ^ 3)) : p6Base343 .V1 y = p6Base343_fast .V1 y := by
  unfold p6Base343 p6Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .V1 .P6) 189 147 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .V1 .P6) = 224 := by decide +kernel
  rw [hb]; ring

private lemma p6Base343_V2 (y : ZMod (7 ^ 3)) : p6Base343 .V2 y = p6Base343_fast .V2 y := by
  unfold p6Base343 p6Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .V2 .P6) 294 245 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .V2 .P6) = 336 := by decide +kernel
  rw [hb]; ring

private lemma p6Tiny343_P2 (y yB : ZMod (7 ^ 3)) : p6Tiny343 .P2 y yB = p6Tiny343_fast .P2 y yB := by
  unfold p6Tiny343 p6Tiny343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P6 .P2) 168 294 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P0 .P2) 329 0 (by decide +kernel) (by decide +kernel) yB]

private lemma p6Tiny343_P4 (y yB : ZMod (7 ^ 3)) : p6Tiny343 .P4 y yB = p6Tiny343_fast .P4 y yB := by
  unfold p6Tiny343 p6Tiny343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P6 .P4) 49 49 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P0 .P4) 91 245 (by decide +kernel) (by decide +kernel) yB]

private lemma p6Tiny343_V0 (y yB : ZMod (7 ^ 3)) : p6Tiny343 .V0 y yB = p6Tiny343_fast .V0 y yB := by
  unfold p6Tiny343 p6Tiny343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P6 .V0) 273 98 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P0 .V0) 14 196 (by decide +kernel) (by decide +kernel) yB]

private lemma p6Tiny343_V1 (y yB : ZMod (7 ^ 3)) : p6Tiny343 .V1 y yB = p6Tiny343_fast .V1 y yB := by
  unfold p6Tiny343 p6Tiny343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P6 .V1) 140 0 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P0 .V1) 112 196 (by decide +kernel) (by decide +kernel) yB]

private lemma p6Tiny343_V2 (y yB : ZMod (7 ^ 3)) : p6Tiny343 .V2 y yB = p6Tiny343_fast .V2 y yB := by
  unfold p6Tiny343 p6Tiny343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P6 .V2) 35 49 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P0 .V2) 224 147 (by decide +kernel) (by decide +kernel) yB]


private def p6H1_343 (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  -globalQ1Disk343 .P6 y +
  log7Mod343 ((mod5To343 (p6_pU1_3.coeff 0) + 7 * mod5To343 (p6_pU1_3.coeff 1) * y + 49 * mod5To343 (p6_pU1_3.coeff 2) * y ^ 2) *
    (mod5To343 (p6_qU1_3.coeff 0) + 7 * mod5To343 (p6_qU1_3.coeff 1) * y + 49 * mod5To343 (p6_qU1_3.coeff 2) * y ^ 2)⁻¹) +
  7 * p6Off343 y + 3 * p6Base343 .P1 y + 2 * p6Base343 .P4 y + 3 * p6Base343 .P5 y +
  3 * p6Base343 .V0 y + 2 * p6Base343 .V1 y + 5 * p6Base343 .V2 y +
  3 * (p6Tiny343 .P4 y (henselM343 (t2P6_m4 0) (t2P6_s5 0) y) +
       p6Tiny343 .V0 y (henselM343 (t2P6_m4 1) (t2P6_s5 1) y) +
       p6Tiny343 .V2 y (henselM343 (t2P6_m4 2) (t2P6_s5 2) y)) +
  2 * (p6Tiny343 .V1 y (henselM343 1630 secP6_s5_1 y) +
       p6Tiny343 .V2 y (henselM343 1838 secP6_s5_2 y))

private def p6H1_343_fast (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  -globalQ1Disk343 .P6 y +
  log7Mod343 ((mod5To343 (p6_pU1_3.coeff 0) + 7 * mod5To343 (p6_pU1_3.coeff 1) * y + 49 * mod5To343 (p6_pU1_3.coeff 2) * y ^ 2) *
    (mod5To343 (p6_qU1_3.coeff 0) + 7 * mod5To343 (p6_qU1_3.coeff 1) * y + 49 * mod5To343 (p6_qU1_3.coeff 2) * y ^ 2)⁻¹) +
  7 * p6Off343_fast y + 3 * p6Base343_fast .P1 y + 2 * p6Base343_fast .P4 y + 3 * p6Base343_fast .P5 y +
  3 * p6Base343_fast .V0 y + 2 * p6Base343_fast .V1 y + 5 * p6Base343_fast .V2 y +
  3 * (p6Tiny343_fast .P4 y (henselM343 (t2P6_m4 0) (t2P6_s5 0) y) +
       p6Tiny343_fast .V0 y (henselM343 (t2P6_m4 1) (t2P6_s5 1) y) +
       p6Tiny343_fast .V2 y (henselM343 (t2P6_m4 2) (t2P6_s5 2) y)) +
  2 * (p6Tiny343_fast .V1 y (henselM343 1630 secP6_s5_1 y) +
       p6Tiny343_fast .V2 y (henselM343 1838 secP6_s5_2 y))

private def p6H2_343 (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  -globalQ2Disk343 .P6 y +
  log7Mod343 ((mod5To343 (p6_pU2_3.coeff 0) + 7 * mod5To343 (p6_pU2_3.coeff 1) * y + 49 * mod5To343 (p6_pU2_3.coeff 2) * y ^ 2) *
    (mod5To343 (p6_qU2_3.coeff 0) + 7 * mod5To343 (p6_qU2_3.coeff 1) * y + 49 * mod5To343 (p6_qU2_3.coeff 2) * y ^ 2)⁻¹) -
  p6Base343 .P1 y - p6Base343 .P2 y + 2 * p6Base343 .P4 y + p6Base343 .V1 y - p6Base343 .V2 y +
  (p6Tiny343 .P2 y (henselM343 (t3P6_m4 0) (t3P6_s5 0) y) +
   p6Tiny343 .V0 y (henselM343 (t3P6_m4 1) (t3P6_s5 1) y) +
   p6Tiny343 .V1 y (henselM343 (t3P6_m4 2) (t3P6_s5 2) y)) -
  (p6Tiny343 .P4 y (henselM343 (t2P6_m4 0) (t2P6_s5 0) y) +
   p6Tiny343 .V0 y (henselM343 (t2P6_m4 1) (t2P6_s5 1) y) +
   p6Tiny343 .V2 y (henselM343 (t2P6_m4 2) (t2P6_s5 2) y))

private def p6H2_343_fast (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  -globalQ2Disk343 .P6 y +
  log7Mod343 ((mod5To343 (p6_pU2_3.coeff 0) + 7 * mod5To343 (p6_pU2_3.coeff 1) * y + 49 * mod5To343 (p6_pU2_3.coeff 2) * y ^ 2) *
    (mod5To343 (p6_qU2_3.coeff 0) + 7 * mod5To343 (p6_qU2_3.coeff 1) * y + 49 * mod5To343 (p6_qU2_3.coeff 2) * y ^ 2)⁻¹) -
  p6Base343_fast .P1 y - p6Base343_fast .P2 y + 2 * p6Base343_fast .P4 y + p6Base343_fast .V1 y - p6Base343_fast .V2 y +
  (p6Tiny343_fast .P2 y (henselM343 (t3P6_m4 0) (t3P6_s5 0) y) +
   p6Tiny343_fast .V0 y (henselM343 (t3P6_m4 1) (t3P6_s5 1) y) +
   p6Tiny343_fast .V1 y (henselM343 (t3P6_m4 2) (t3P6_s5 2) y)) -
  (p6Tiny343_fast .P4 y (henselM343 (t2P6_m4 0) (t2P6_s5 0) y) +
   p6Tiny343_fast .V0 y (henselM343 (t2P6_m4 1) (t2P6_s5 1) y) +
   p6Tiny343_fast .V2 y (henselM343 (t2P6_m4 2) (t2P6_s5 2) y))

private lemma p6H1_343_eq_fast (y : ZMod (7 ^ 3)) : p6H1_343 y = p6H1_343_fast y := by
  unfold p6H1_343 p6H1_343_fast
  rw [p6Off343_eq, p6Base343_P1, p6Base343_P4, p6Base343_P5, p6Base343_V0, p6Base343_V1, p6Base343_V2,
    p6Tiny343_P4, p6Tiny343_V0, p6Tiny343_V2, p6Tiny343_V1, p6Tiny343_V2]

private lemma p6H2_343_eq_fast (y : ZMod (7 ^ 3)) : p6H2_343 y = p6H2_343_fast y := by
  unfold p6H2_343 p6H2_343_fast
  rw [p6Base343_P1, p6Base343_P2, p6Base343_P4, p6Base343_V1, p6Base343_V2,
    p6Tiny343_P2, p6Tiny343_V0, p6Tiny343_V1, p6Tiny343_P4, p6Tiny343_V0, p6Tiny343_V2]

private lemma p6_uniq_mod343 (y : ZMod (7 ^ 3)) (h : p6H1_343 y = 0 ∧ p6H2_343 y = 0) : mod49To7 (mod343To49 y) = 0 := by
  rw [p6H1_343_eq_fast, p6H2_343_eq_fast] at h
  revert y h; decide +kernel

private lemma p6_g1_mod49 : mod343To49 (p6H2_343_fast 1) - mod343To49 (p6H2_343_fast (-1)) = 7 * (2 * (5 : ZMod (7 ^ 2))) := by
  decide +kernel

-- Separate p6_H1_zero (mod 343)!
private lemma p6_H1_zero (m : ℤ_[7]) (hm : m ≠ 0) (T2_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2))
    (hHess : qcHessPrim (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2 ≠ 0)
    (hDx : qfDx (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2 ≠ 0)
    (h1 : qcH1 .P6 m T2_div hT2.deg = 0) :
    p6H1_343 (mod5To343 (PadicInt.toZModPow 5 m)) = 0 := by
  rcases t2P6_cert with ⟨vA2, hM2, m0_2, h0_2, h1_2, hfA2_5, hm4_2, hs5_2, _, _, hT2_all⟩
  rcases secP6_cert with ⟨m0_s1, m0_s2, h0_s1, h1_s1, h0_s2, h1_s2, hm4_s1, hm4_s2, hs5_s1, hs5_s2, hsec_all⟩
  let fA2 := chowMovingF 0 (t2PwPS .P6 0) vA2 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P6_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P6_b s)) hM2
  rcases toModSer5_coords .P6 with ⟨hx5, hy5, hz5⟩
  let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
  let f2P0PS := Stage2.evalV 3 fA2 1 0 0
  let f4PS := qcF4Prim (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
  let l1PS := (diskSpec .P6).xPS + (diskSpec .P6).yPS + (diskSpec .P6).zPS
  let l0PS := lineL0 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
  let lsecPS := PowerSeries.C (diskSpec .P4).y0 * (diskSpec .P6).zPS - PowerSeries.C (diskSpec .P4).z0 * (diskSpec .P6).yPS
  let ltanPS := PowerSeries.C (diskSpec .P4).x0 * qfDx (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS +
    PowerSeries.C (diskSpec .P4).y0 * qfDy (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS +
    PowerSeries.C (diskSpec .P4).z0 * qfDz (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
  have hf2Q_5 : toModSer5 f2QPS = p6_f2Q_5 := by
    dsimp only [f2QPS]; rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P6_fA5 from funext hfA2_5, hx5, hy5, hz5]; decide +kernel
  have hf2P0_5 : toModSer5 f2P0PS = p6_f2P0_5 := by
    dsimp only [f2P0PS]; rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P6_fA5 from funext hfA2_5, map_one, map_zero]; decide +kernel
  have hf4_5 : toModSer5 f4PS = p6_f4_5 := by
    simp only [f4PS, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hx5, hy5, hz5]; decide +kernel
  have hz_5 : toModSer5 (diskSpec .P6).zPS = p6_z_5 := by rw [hz5]; decide +kernel
  have hL1_5 : toModSer5 l1PS = p6_l1_5 := by simp only [l1PS, map_add, hx5, hy5, hz5]; decide +kernel
  have hL0_5 : toModSer5 l0PS = p6_l0_5 := by simp only [l0PS, lineL0, map_add, map_mul, map_ofNat, hy5, hz5]; decide +kernel
  let pU1 := f2P0PS ^ 3 * lsecPS ^ 2 * f4PS ^ 3 * l0PS ^ 13
  let qU1 := f2QPS ^ 3 * ltanPS ^ 2 * (diskSpec .P6).zPS ^ 9 * l1PS ^ 3
  have hpU1_M3 : toModSerN 3 pU1 = p6_pU1_3 := by
    dsimp only [pU1, lsecPS]
    simp only [map_mul, map_pow, toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hf2P0_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 secP6_hlsecP0),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hf4_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hL0_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU1_M3 : toModSerN 3 qU1 = p6_qU1_3 := by
    dsimp only [qU1, ltanPS]
    simp only [map_mul, map_pow, toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hf2Q_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 secP6_hltanA),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hz_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hL1_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU1_u : PadicInt.toZMod (PowerSeries.constantCoeff pU1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU1) = p6_pU1_3.coeff 0 := congrArg (fun s : ModSerN 3 => s.coeff 0) hpU1_M3
    rw [hc]; decide
  have hqU1_u : PadicInt.toZMod (PowerSeries.constantCoeff qU1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU1) = p6_qU1_3.coeff 0 := congrArg (fun s : ModSerN 3 => s.coeff 0) hqU1_M3
    rw [hc]; decide
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let p := diskParam .P6 m
  have hne_u : ∀ (q : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0 →
      (ev q : ℚ_[7]) ≠ 0 := fun q hq h0 =>
    hq (by rw [← toZMod_evalPS (dvd_mul_right 7 m) q, PadicInt.coe_eq_zero.mp h0, map_zero])
  have hf2Q_u : PadicInt.toZMod (PowerSeries.constantCoeff f2QPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2QPS).c0 ≠ 0; rw [hf2Q_5]; decide
  have hf2P0_u : PadicInt.toZMod (PowerSeries.constantCoeff f2P0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2P0PS).c0 ≠ 0; rw [hf2P0_5]; decide
  have hf4_u : PadicInt.toZMod (PowerSeries.constantCoeff f4PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f4PS).c0 ≠ 0; rw [hf4_5]; decide
  have hz_u : PadicInt.toZMod (PowerSeries.constantCoeff (diskSpec .P6).zPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 (diskSpec .P6).zPS).c0 ≠ 0; rw [hz_5]; decide
  have hl0_u : PadicInt.toZMod (PowerSeries.constantCoeff l0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 l0PS).c0 ≠ 0; rw [hL0_5]; decide
  have hf2Q_ne := hne_u f2QPS hf2Q_u; have hf2P0_ne := hne_u f2P0PS hf2P0_u
  have hf4_ne := hne_u f4PS hf4_u; have hz_ne := hne_u (diskSpec .P6).zPS hz_u; have hl0_ne := hne_u l0PS hl0_u
  have hl1_ne : ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P6 m
  have hHess_ne : ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr hHess
  have hDx_ne : ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr hDx
  rcases hT2_all m hm T2_div hT2 hf2Q_ne hf2P0_ne with ⟨_, hd_T2, hv_T2⟩
  rcases hsec_all m hHess_ne hDx_ne with ⟨hlsec_u, hltan_u, _, _, _, _, hd_tan, hv_tan⟩
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .P6 .P1 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .P6 .P4 (by decide) (by decide) m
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
        (((diskSpec .P4).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P4).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P4).z0 * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2) /
        (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (((diskSpec .P4).y0 * p.2.2 - (diskSpec .P4).z0 * p.2.1 : ℤ_[7]) : ℚ_[7]) ^ 2)) +
      log7 (qcPsi1Q7 .P6 m) =
      log7 ((ev pU1 : ℚ_[7]) / (ev qU1 : ℚ_[7])) := by
    have hev_lsec : (diskSpec .P4).y0 * p.2.2 - (diskSpec .P4).z0 * p.2.1 = ev lsecPS := by
      simp only [ev, p, lsecPS, map_sub, map_mul, evalPS_C]; rfl
    have hev_ltan : (diskSpec .P4).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P4).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P4).z0 * qfDz p.1 p.2.1 p.2.2 = ev ltanPS := by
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
        (ev (diskSpec .P6).zPS : ℚ_[7]) ^ 9 * ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 13 := by
      have h : qcPsi1Den p.1 p.2.1 p.2.2 = (ev (diskSpec .P6).zPS) ^ 9 * qcHessPrim p.1 p.2.1 p.2.2 * (p.1 + p.2.1 + p.2.2) ^ 13 := by
        simp only [ev, p, qcPsi1Den, lineL1, map_add, map_mul, map_pow]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow]; simp
    have hA_ne : ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf2Q_ne (pow_ne_zero 3 hl1_ne)) hf2P0_ne
    have hB_ne : (((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) / (ev ltanPS : ℚ_[7]) ^ 2) /
        (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (ev lsecPS : ℚ_[7]) ^ 2) ≠ 0 :=
      div_ne_zero (div_ne_zero (mul_ne_zero hHess_ne (hL1_coe.symm ▸ hl1_ne)) (pow_ne_zero 2 hltan_ne)) (div_ne_zero hDx_ne (pow_ne_zero 2 hlsec_ne))
    have hD_ne : qcPsi1Q7 .P6 m ≠ 0 := by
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
        (h1 : vl1 ≠ 0) (h2 : vf2Q ≠ 0) (h3 : vf2P0 ≠ 0) (h4 : vl0 ≠ 0) (h5 : vlsec ≠ 0)
        (h6 : vltan ≠ 0) (h7 : vf4 ≠ 0) (h8 : vz ≠ 0) (h9 : vHess ≠ 0) (h10 : vDx ≠ 0)
      simp only [zpow_neg, zpow_ofNat]; field_simp :
      ∀ (vl1 vf2Q vf2P0 vl0 vlsec vltan vf4 vz vHess vDx : ℚ_[7]),
        vl1 ≠ 0 → vf2Q ≠ 0 → vf2P0 ≠ 0 → vl0 ≠ 0 → vlsec ≠ 0 → vltan ≠ 0 → vf4 ≠ 0 → vz ≠ 0 → vHess ≠ 0 → vDx ≠ 0 →
        ((vf2Q / vl1 ^ 3 / vf2P0) ^ (-3 : ℤ)) *
        ((vHess * vl1 / vltan ^ 2) / (vDx / vlsec ^ 2)) *
        ((vf4 ^ 3 * vDx * vl0 ^ 13) / (vz ^ 9 * vHess * vl1 ^ 13)) =
        (vf2P0 ^ 3 * vlsec ^ 2 * vf4 ^ 3 * vl0 ^ 13) / (vf2Q ^ 3 * vltan ^ 2 * vz ^ 9 * vl1 ^ 3))
      _ _ _ _ _ _ _ _ _ _ hl1_ne hf2Q_ne hf2P0_ne hl0_ne hlsec_ne hltan_ne hf4_ne hz_ne hHess_ne hDx_ne
  have h0 := congrArg (fun x => mod5To343 (PadicInt.toZModPow 5 x)) h1'
  rw [map_zero, map_zero] at h0; rw [← h0]
  let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P4).x0) (PowerSeries.C (diskSpec .P4).y0)
    (PowerSeries.C (diskSpec .P4).z0) (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
  let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P6_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
  let mS1 := m0_s1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .V1 m0_s1 h0_s1 h1_s1)
  let mS2 := m0_s2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .V2 m0_s2 h0_s2 h1_s2)
  have hmT2 : ∀ j : Fin 3, mod5To343 (PadicInt.toZModPow 5 (mB2 j)) =
      henselM343 (t2P6_m4 j) (t2P6_s5 j) (mod5To343 (PadicInt.toZModPow 5 m)) := fun j =>
    mod5To343_hensel_root 3 (t2P6_B3 j) fA2 (m0_2 j) (h0_2 j) (h1_2 j) (t2P6_m4 j) (t2P6_s5 j) (hm4_2 j) (hs5_2 j) m
  have hmS1 : mod5To343 (PadicInt.toZModPow 5 mS1) = henselM343 1630 secP6_s5_1 (mod5To343 (PadicInt.toZModPow 5 m)) :=
    mod5To343_hensel_root 1 .V1 LsecPS m0_s1 h0_s1 h1_s1 1630 secP6_s5_1 hm4_s1 hs5_s1 m
  have hmS2 : mod5To343 (PadicInt.toZModPow 5 mS2) = henselM343 1838 secP6_s5_2 (mod5To343 (PadicInt.toZModPow 5 m)) :=
    mod5To343_hensel_root 1 .V2 LsecPS m0_s2 h0_s2 h1_s2 1838 secP6_s5_2 hm4_s2 hs5_s2 m
  have hcomb_eq : mod5To343 (PadicInt.toZModPow 5 (
      -trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P6 m))) +
      log7 ((ev pU1 : ℚ_[7]) / (ev qU1 : ℚ_[7])) +
      7 * h7LocQ7 (ptDiv0Q7 .P6 m) baseOffsetQ7 +
      3 * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .P1) +
      2 * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .P4) +
      3 * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .P5) +
      3 * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .V0) +
      2 * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .V1) +
      5 * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .V2) +
      3 * ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P6 m) ⟨tinyDiv [(t2P6_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩ +
      2 * (h7LocQ7 (ptDiv0Q7 .P6 m) ⟨tinyDiv [(.V1, mS1, 0)], degDiv_tinyDiv _⟩ +
           h7LocQ7 (ptDiv0Q7 .P6 m) ⟨tinyDiv [(.V2, mS2, 0)], degDiv_tinyDiv _⟩))) =
      p6H1_343 (mod5To343 (PadicInt.toZModPow 5 m)) := by
    dsimp only [ev]
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, Fin.sum_univ_three,
      toZModPow5_trueGlobalQ1_disk, mod5To343_globalQ1Disk5,
      mod5To343_log7_unit_div_N3 hpU1_u hqU1_u hpU1_M3 hqU1_M3,
      toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To343_h7TinyBaseOffset5,
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P6 .P1 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P6 .P4 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P6 .P5 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P6 .V0 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P6 .V1 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P6 .V2 (by decide) (by decide),
      mod5To343_h7TinyBaseAlt5]
    rw [mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P6 (t2P6_B3 0) (by decide) (by decide),
      mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P6 (t2P6_B3 1) (by decide) (by decide),
      mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P6 (t2P6_B3 2) (by decide) (by decide),
      mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P6 .V1 (by decide) (by decide),
      mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P6 .V2 (by decide) (by decide),
      hmT2 0, hmT2 1, hmT2 2, hmS1, hmS2]
    rw [show t2P6_B3 0 = .P4 from rfl, show t2P6_B3 1 = .V0 from rfl, show t2P6_B3 2 = .V2 from rfl]
    unfold p6H1_343 p6Base343 p6Tiny343 p6Off343; ring
  rw [← hcomb_eq]; congr 2
  dsimp only [ev, p, f2QPS, f2P0PS, fA2, LsecPS] at hlog_comb ⊢
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    show rlineWDiv 0 = 0 from rfl, h7LocQ7_zero_right, add_zero, zero_add, Fin.sum_univ_three,
    Nat.cast_one, Int.cast_one, one_mul, Int.cast_ofNat]
  rw [show baseAltQ7 (t2P6_B3 0) = baseAltQ7 .P4 from rfl, show baseAltQ7 (t2P6_B3 1) = baseAltQ7 .V0 from rfl,
    show baseAltQ7 (t2P6_B3 2) = baseAltQ7 .V2 from rfl]
  linear_combination -hlog_comb

-- Separate p6_c0_zero!
private lemma p6_c0_zero
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P6_B3 j)) = 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P6_B3 j)) = 0)
    (hm0_20 : m0_2 0 = 0) (hm0_30 : m0_3 0 = 0)
    (hfA20_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P6_fA0Q)
    (hfA30_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P6_fA0Q)
    (q3Q qXmYmZ : PowerSeries ℤ_[7])
    (hq3Q_c0 : ((PowerSeries.constantCoeff q3Q : ℤ_[7]) : ℚ_[7]) = (p6_f3Q_Q2.coeff ⟨1, by omega⟩ : ℚ_[7]))
    (hqXmYmZ_c0 : ((PowerSeries.constantCoeff qXmYmZ : ℤ_[7]) : ℚ_[7]) = (p6_xmyz_Q2.coeff ⟨1, by omega⟩ : ℚ_[7])) :
    let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
    let f2P0PS := Stage2.evalV 3 fA2 1 0 0
    let f3P0PS := Stage2.evalV 3 fA3 1 0 0
    let g5PS := qcG5Prim (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
    let f4PS := qcF4Prim (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
    let xmzPS := (diskSpec .P6).xPS - (diskSpec .P6).zPS
    let pU2 := -(f3P0PS * f2QPS * g5PS * qXmYmZ)
    let qU2 := q3Q * f2P0PS * f4PS * xmzPS * (diskSpec .P6).zPS;
    (-trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P6 0)))) +
    log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) -
    h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .P1) -
    h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .P2) +
    2 * h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .P4) +
    h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .V1) -
    h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .V2) +
    (∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P6) ⟨tinyDiv [(t3P6_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) -
    (∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P6) ⟨tinyDiv [(t2P6_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) = 0 := by
  intro f2QPS f2P0PS f3P0PS g5PS f4PS xmzPS pU2 qU2
  have h30_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P6_fA0Q ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨(3, 0, 0), by decide⟩; simp [Stage2.mapV, t3P6_fA0Q, mkV3] at h
  have h20_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P6_fA0Q ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨(3, 0, 0), by decide⟩; simp [Stage2.mapV, t2P6_fA0Q, mkV3] at h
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
  have hdiv20 := p6_fA20_divHom fA2 m0_2 h0_2 hfA20_rat h20_ne
  have hdiv30 := p6_fA30_divHom fA3 m0_3 h0_3 hfA30_rat h30_ne
  let u :=
    (Stage2.toFuncFieldUnit 3 _ h30_ne) ^ (1 : ℤ) *
    (Stage2.toFuncFieldUnit 3 _ h20_ne) ^ (-1 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hZ_ne) ^ (3 : ℤ) *
    (Stage2.toFuncFieldUnit 2 _ hY2_ne) ^ (-2 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hXmZ_ne) ^ (2 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hXmYmZ_ne) ^ (-1 : ℤ)
  have hdiv_u : Stage2.divFunc u =
      ((4 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P4) + (4 : ℤ) • (baseAltQ7 .P3 - baseAltQ7 .P4)) -
      baseAltQ7 .P1 - baseAltQ7 .P2 + (2 : ℤ) • baseAltQ7 .P4 + baseAltQ7 .V1 - baseAltQ7 .V2 +
      (∑ j : Fin 3, ⟨tinyDiv [(t3P6_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) -
      (∑ j : Fin 3, ⟨tinyDiv [(t2P6_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) := by
    apply Subtype.ext; change Stage2.divFuncRaw u = _
    simp only [u, Stage2.divFuncRaw_mul, divFuncRaw_zpow, divFuncRaw_toFuncFieldUnit_eq]
    rw [hdiv30, hdiv20, divHom_Z_Q7_occ hZ_ne, divHom_Y2mXZ_Q7_occ hY2_ne, divHom_XmZ_Q7_occ hXmZ_ne, divHom_XmYmZ_Q7_occ hXmYmZ_ne]
    ext pl
    simp only [Fin.sum_univ_three, AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul,
      baseAltQ7, tinyDiv, t3P6_B3, t2P6_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hm0_30, hm0_20, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      smul_eq_mul, add_zero]
    ring
  have hlead := (p6_uConst_lead h30_ne h20_ne hZ_ne hY2_ne hXmZ_ne hXmYmZ_ne).2
  have hloc_u : h7LocQ7 (baseDiv0Q7 .P6) (Stage2.divFunc u) =
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P6 0))) + 4 * log7 (3 : ℚ_[7]) -
      h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .P1) -
      h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .P2) +
      2 * h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .P4) +
      h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .V1) -
      h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .V2) +
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P6) ⟨tinyDiv [(t3P6_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P6) ⟨tinyDiv [(t2P6_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
    have hdB : ∀ (B : Disk11), B ≠ .P6 → B ≠ .P0 → Disjoint (baseDiv0Q7 .P6).1.support (baseAltQ7 B).1.support :=
      fun B h6 h0 => disjoint_ptDiv0Q7_baseAltQ7 .P6 B h6.symm h0 0
    have hdT : ∀ (B : Disk11) (x : ℤ_[7]), B ≠ .P6 → B ≠ .P0 → Disjoint (baseDiv0Q7 .P6).1.support (tinyDiv [(B, x, 0)]).support :=
      fun B x h6 h0 => disjoint_ptDiv0Q7_tinyDiv1 .P6 B h6 h0 0 x
    have hd_EP6 : Disjoint (baseDiv0Q7 .P6).1.support
        ((4 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P4) + (4 : ℤ) • (baseAltQ7 .P3 - baseAltQ7 .P4)).1.support :=
      disjoint_support_add
        (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) (disjoint_support_sub (hdB .P1 (by decide) (by decide)) (hdB .P4 (by decide) (by decide))))
        (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) (disjoint_support_sub (hdB .P3 (by decide) (by decide)) (hdB .P4 (by decide) (by decide))))
    have hd_t3 : Disjoint (baseDiv0Q7 .P6).1.support (∑ j : Fin 3, (⟨tinyDiv [(t3P6_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7])).1.support := by
      rw [Fin.sum_univ_three]
      exact disjoint_support_add (disjoint_support_add (hdT (t3P6_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P6_B3 1) (m0_3 1) (by decide) (by decide))) (hdT (t3P6_B3 2) (m0_3 2) (by decide) (by decide))
    have hd_t2 : Disjoint (baseDiv0Q7 .P6).1.support (∑ j : Fin 3, (⟨tinyDiv [(t2P6_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7])).1.support := by
      rw [Fin.sum_univ_three]
      exact disjoint_support_add (disjoint_support_add (hdT (t2P6_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P6_B3 1) (m0_2 1) (by decide) (by decide))) (hdT (t2P6_B3 2) (m0_2 2) (by decide) (by decide))
    rw [hdiv_u]
    have h1 := disjoint_support_sub hd_EP6 (hdB .P1 (by decide) (by decide))
    have h2 := disjoint_support_sub h1 (hdB .P2 (by decide) (by decide))
    have h3 := disjoint_support_add h2 (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (hdB .P4 (by decide) (by decide)))
    have h4 := disjoint_support_add h3 (hdB .V1 (by decide) (by decide))
    have h5 := disjoint_support_sub h4 (hdB .V2 (by decide) (by decide))
    have h6 := disjoint_support_add h5 hd_t3
    rw [h7LocQ7_sub_right h6 hd_t2, h7LocQ7_add_right h5 hd_t3,
      h7LocQ7_sub_right h4 (hdB .V2 (by decide) (by decide)),
      h7LocQ7_add_right h3 (hdB .V1 (by decide) (by decide)),
      h7LocQ7_add_right h2 (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) (hdB .P4 (by decide) (by decide))),
      h7LocQ7_sub_right h1 (hdB .P2 (by decide) (by decide)),
      h7LocQ7_sub_right hd_EP6 (hdB .P1 (by decide) (by decide)),
      h7LocQ7_zsmul_right 2 (hdB .P4 (by decide) (by decide))]
    have hG2 := trueGlobalQ2_P6_eq
    have hEP6_eq : (4 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P4) + (4 : ℤ) • (baseAltQ7 .P3 - baseAltQ7 .P4) =
        (4 : ℤ) • (baseDiv0Q7 .P1 - baseDiv0Q7 .P4) + (4 : ℤ) • (baseDiv0Q7 .P3 - baseDiv0Q7 .P4) := by
      apply Subtype.ext; ext v
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, baseAltQ7, baseDiv0Q7,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    have hsum3 : h7LocQ7 (baseDiv0Q7 .P6) (∑ j : Fin 3, ⟨tinyDiv [(t3P6_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) =
        ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P6) ⟨tinyDiv [(t3P6_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three,
        h7LocQ7_add_right (disjoint_support_add (hdT (t3P6_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P6_B3 1) (m0_3 1) (by decide) (by decide))) (hdT (t3P6_B3 2) (m0_3 2) (by decide) (by decide)),
        h7LocQ7_add_right (hdT (t3P6_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P6_B3 1) (m0_3 1) (by decide) (by decide))]
    have hsum2 : h7LocQ7 (baseDiv0Q7 .P6) (∑ j : Fin 3, ⟨tinyDiv [(t2P6_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) =
        ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P6) ⟨tinyDiv [(t2P6_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three,
        h7LocQ7_add_right (disjoint_support_add (hdT (t2P6_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P6_B3 1) (m0_2 1) (by decide) (by decide))) (hdT (t2P6_B3 2) (m0_2 2) (by decide) (by decide)),
        h7LocQ7_add_right (hdT (t2P6_B3 0) (m0_2 0) (by decide) (by decide)) (hdT (t2P6_B3 1) (m0_2 1) (by decide) (by decide))]
    rw [hEP6_eq, hsum3, hsum2]; push_cast; linear_combination hG2
  have hpq0 : ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) = -2 := by
    have hev0 : ∀ p : PowerSeries ℤ_[7], evalPS 0 (dvd_zero 7) p = PowerSeries.constantCoeff p := fun p => evalPSFun_zero_arg p
    rw [hev0 pU2, hev0 qU2]
    have hP6c0 : algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P6).xPS) = 1 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P6).yPS) = (3 : ℚ_[7]) / 5 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P6).zPS) = (2 : ℚ_[7]) / 5 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P6).coeff0_coords.1]; exact rat_coords_P6.1
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P6).coeff0_coords.2.1]; simpa using rat_coords_P6.2.1
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P6).coeff0_coords.2.2]; simpa using rat_coords_P6.2.2
    have hf3P0_0 : ((PowerSeries.constantCoeff f3P0PS : ℤ_[7]) : ℚ_[7]) = 3 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA3 1 0 0)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA30_rat, map_one, map_zero, map_one, map_zero,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t3P6_fA0Q 1 0 0 = 3)
    have hf2P0_0 : ((PowerSeries.constantCoeff f2P0PS : ℤ_[7]) : ℚ_[7]) = (3 : ℚ_[7]) / 2 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA2 1 0 0)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA20_rat, map_one, map_zero, map_one, map_zero,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P6_fA0Q 1 0 0 = (3 : ℚ) / 2)
    have hf2Q_0 : ((PowerSeries.constantCoeff f2QPS : ℤ_[7]) : ℚ_[7]) = (-108 : ℚ_[7]) / 125 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA2 _ _ _)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA20_rat, hP6c0.1, hP6c0.2.1, hP6c0.2.2,
        ← map_one (Rat.castHom ℚ_[7]), show ((3 : ℚ_[7]) / 5) = Rat.castHom ℚ_[7] ((3 : ℚ) / 5) by norm_num,
        show ((2 : ℚ_[7]) / 5) = Rat.castHom ℚ_[7] ((2 : ℚ) / 5) by norm_num, ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P6_fA0Q 1 ((3 : ℚ) / 5) ((2 : ℚ) / 5) = (-108 : ℚ) / 125)
    have hg5_0 : ((PowerSeries.constantCoeff g5PS : ℤ_[7]) : ℚ_[7]) = (-864 : ℚ_[7]) / 3125 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff g5PS) = _
      simp only [g5PS, qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hP6c0.1, hP6c0.2.1, hP6c0.2.2]; norm_num
    have hf4_0 : ((PowerSeries.constantCoeff f4PS : ℤ_[7]) : ℚ_[7]) = (64 : ℚ_[7]) / 625 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff f4PS) = _
      simp only [f4PS, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hP6c0.1, hP6c0.2.1, hP6c0.2.2]; norm_num
    have hxmz_0 : ((PowerSeries.constantCoeff xmzPS : ℤ_[7]) : ℚ_[7]) = (3 : ℚ_[7]) / 5 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff xmzPS) = _
      simp only [xmzPS, map_sub, hP6c0.1, hP6c0.2.2]; norm_num
    have hz_0 : ((PowerSeries.constantCoeff (diskSpec .P6).zPS : ℤ_[7]) : ℚ_[7]) = (2 : ℚ_[7]) / 5 := hP6c0.2.2
    simp only [pU2, qU2, map_neg, map_mul, PadicInt.coe_neg, PadicInt.coe_mul, hf3P0_0, hf2Q_0, hg5_0, hqXmYmZ_c0,
      hq3Q_c0, hf2P0_0, hf4_0, hxmz_0, hz_0]
    norm_num [p6_f3Q_Q2, p6_xmyz_Q2]
  have hlog_sum : log7 ((-81 : ℚ_[7]) / 2) + log7 (-2 : ℚ_[7]) - 4 * log7 (3 : ℚ_[7]) = 0 := by
    have h4 : (4 : ℤ_[7]) * log7 (3 : ℚ_[7]) = log7 ((3 : ℚ_[7]) ^ (4 : ℕ)) := by
      simpa using (log7_pow (by norm_num : (3 : ℚ_[7]) ≠ 0) 4).symm
    rw [h4, ← log7_mul (by norm_num) (by norm_num),
      show ((-81 : ℚ_[7]) / 2) * (-2 : ℚ_[7]) = (3 : ℚ_[7]) ^ (4 : ℕ) by norm_num, sub_self]
  rw [hpq0]; linear_combination hloc_u.symm + hlead + hlog_sum

private lemma p6_H2_zero
    (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2))
    (h2 : qcH2 .P6 m T2_div T3_div hT2.deg hT3.deg = 0)
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P6_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P6_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P6_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P6_B3 j)))) ≠ 0)
    (hf2Q_5 : toModSer5 (Stage2.evalV 3 fA2 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) = p6_f2Q_5)
    (hf2P0_5 : toModSer5 (Stage2.evalV 3 fA2 1 0 0) = p6_f2P0_5)
    (hf3P0_5 : toModSer5 (Stage2.evalV 3 fA3 1 0 0) = p6_f3P0_5)
    (hg5_5 : toModSer5 (qcG5Prim (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) = p6_g5_5)
    (hf4_5 : toModSer5 (qcF4Prim (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) = p6_f4_5)
    (hxmz_5 : toModSer5 ((diskSpec .P6).xPS - (diskSpec .P6).zPS) = p6_xmz_5)
    (hz_5 : toModSer5 (diskSpec .P6).zPS = p6_z_5)
    (hT2_all :
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) : ℚ_[7]) ≠ 0 →
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7]) ≠ 0 →
      let mB : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P6_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2P6_m4 j) (t2P6_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .P6 m).1.support (subD0Q7 3 T2_div hT2.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .P6 m) (subD0Q7 3 T2_div hT2.deg) =
        log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) : ℚ_[7]) /
          (((diskParam .P6 m).1 : ℚ_[7]) + (diskParam .P6 m).2.1 + (diskParam .P6 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7])) +
        (([0].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P6 m) baseOffsetQ7 +
        ([0].map (fun l => h7LocQ7 (ptDiv0Q7 .P6 m) (rlineWDiv l))).sum -
        ([(.P1, (2 : ℤ)), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 (t2P6_B3 j)) + h7LocQ7 (ptDiv0Q7 .P6 m) ⟨tinyDiv [(t2P6_B3 j, mB j, 0)], degDiv_tinyDiv _⟩))
    (hT3_all :
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) : ℚ_[7]) ≠ 0 →
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7]) ≠ 0 →
      let mB : Fin 3 → ℤ_[7] := fun j => m0_3 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA3 (t3P6_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3P6_m4 j) (t3P6_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .P6 m).1.support (subD0Q7 4 T3_div hT3.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .P6 m) (subD0Q7 4 T3_div hT3.deg) =
        log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) : ℚ_[7]) /
          (((diskParam .P6 m).1 : ℚ_[7]) + (diskParam .P6 m).2.1 + (diskParam .P6 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7])) +
        (([0].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P6 m) baseOffsetQ7 +
        ([0].map (fun l => h7LocQ7 (ptDiv0Q7 .P6 m) (rlineWDiv l))).sum -
        ([(.P4, (1 : ℤ)), (.P5, 1)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 (t3P6_B3 j)) + h7LocQ7 (ptDiv0Q7 .P6 m) ⟨tinyDiv [(t3P6_B3 j, mB j, 0)], degDiv_tinyDiv _⟩))
    (q3Q qXmYmZ : PowerSeries ℤ_[7])
    (hq3Q_u : PadicInt.toZMod (PowerSeries.constantCoeff q3Q) ≠ 0)
    (hqXmYmZ_u : PadicInt.toZMod (PowerSeries.constantCoeff qXmYmZ) ≠ 0)
    (h3Q_ev : evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) q3Q)
    (hxmyz_ev : evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec .P6).xPS - (diskSpec .P6).yPS - (diskSpec .P6).zPS) = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) qXmYmZ) :
    let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
    let f2P0PS := Stage2.evalV 3 fA2 1 0 0
    let f3P0PS := Stage2.evalV 3 fA3 1 0 0
    let g5PS := qcG5Prim (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
    let f4PS := qcF4Prim (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
    let xmzPS := (diskSpec .P6).xPS - (diskSpec .P6).zPS
    let pU2 := -(f3P0PS * f2QPS * g5PS * qXmYmZ)
    let qU2 := q3Q * f2P0PS * f4PS * xmzPS * (diskSpec .P6).zPS
    let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P6_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : Fin 3 → ℤ_[7] := fun j => m0_3 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA3 (t3P6_B3 j) (m0_3 j) (h0_3 j) (h1_3 j));
    (-trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P6 m)))) +
    log7 ((evalPS (7 * m) (dvd_mul_right 7 m) pU2 : ℚ_[7]) / (evalPS (7 * m) (dvd_mul_right 7 m) qU2 : ℚ_[7])) -
    h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .P1) -
    h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .P2) +
    2 * h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .P4) +
    h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .V1) -
    h7LocQ7 (ptDiv0Q7 .P6 m) (baseAltQ7 .V2) +
    (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P6 m) ⟨tinyDiv [(t3P6_B3 j, mB3 j, 0)], degDiv_tinyDiv _⟩) -
    (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P6 m) ⟨tinyDiv [(t2P6_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩) = 0 := by
  intro f2QPS f2P0PS f3P0PS g5PS f4PS xmzPS pU2 qU2 mB2 mB3
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let p := diskParam .P6 m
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
  have hg5_u : PadicInt.toZMod (PowerSeries.constantCoeff g5PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 g5PS).c0 ≠ 0; rw [hg5_5]; decide
  have hf4_u : PadicInt.toZMod (PowerSeries.constantCoeff f4PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f4PS).c0 ≠ 0; rw [hf4_5]; decide
  have hxmz_u : PadicInt.toZMod (PowerSeries.constantCoeff xmzPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 xmzPS).c0 ≠ 0; rw [hxmz_5]; decide
  have hz_u : PadicInt.toZMod (PowerSeries.constantCoeff (diskSpec .P6).zPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 (diskSpec .P6).zPS).c0 ≠ 0; rw [hz_5]; decide
  have hf3Q_ne : (ev (Stage2.evalV 3 fA3 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) : ℚ_[7]) ≠ 0 := by
    rw [show ev (Stage2.evalV 3 fA3 _ _ _) = (7 * m) ^ 1 * ev q3Q from h3Q_ev, PadicInt.coe_mul, PadicInt.coe_pow]
    exact mul_ne_zero (pow_ne_zero 1 h7m_ne) (hne_u q3Q hq3Q_u)
  rcases hT2_all (hne_u f2QPS hf2Q_u) (hne_u f2P0PS hf2P0_u) with ⟨_, hd_T2, hv_T2⟩
  rcases hT3_all hf3Q_ne (hne_u f3P0PS hf3P0_u) with ⟨_, hd_T3, hv_T3⟩
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .P6 .P1 (by decide) (by decide) m
  have hd_P2 := disjoint_ptDiv0Q7_baseAltQ7 .P6 .P2 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .P6 .P4 (by decide) (by decide) m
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
      -log7 (((ev (Stage2.evalV 3 fA3 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7])) +
      log7 (((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7])) +
      log7 (qcPsi2Q7 .P6 m) =
      log7 ((ev pU2 : ℚ_[7]) / (ev qU2 : ℚ_[7])) := by
    have hl1_ne : ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P6 m
    have hf2Q_ne := hne_u f2QPS hf2Q_u; have hf2P0_ne := hne_u f2P0PS hf2P0_u; have hf3P0_ne := hne_u f3P0PS hf3P0_u
    have hg5_ne := hne_u g5PS hg5_u; have hf4_ne := hne_u f4PS hf4_u; have hxmz_ne := hne_u xmzPS hxmz_u; have hz_ne := hne_u (diskSpec .P6).zPS hz_u
    have hq3Q_ne := hne_u q3Q hq3Q_u; have hqXmYmZ_ne := hne_u qXmYmZ hqXmYmZ_u
    have hp2N : ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        -((ev g5PS : ℚ_[7]) * (ev ((diskSpec .P6).xPS - (diskSpec .P6).yPS - (diskSpec .P6).zPS) : ℚ_[7])) := by
      have h : qcPsi2Num p.1 p.2.1 p.2.2 = -(ev g5PS * ev ((diskSpec .P6).xPS - (diskSpec .P6).yPS - (diskSpec .P6).zPS)) := by
        simp only [ev, p, qcPsi2Num, g5PS, qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_neg, PadicInt.coe_mul]
    have hp2D : ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev f4PS : ℚ_[7]) * (ev xmzPS : ℚ_[7]) * (ev (diskSpec .P6).zPS : ℚ_[7]) := by
      have h : qcPsi2Den p.1 p.2.1 p.2.2 = ev f4PS * ev xmzPS * ev (diskSpec .P6).zPS := by
        simp only [ev, p, qcPsi2Den, f4PS, qcF4Prim, xmzPS, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul]
    have hA_ne : ((ev (Stage2.evalV 3 fA3 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf3Q_ne (pow_ne_zero 3 hl1_ne)) hf3P0_ne
    have hB_ne : ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf2Q_ne (pow_ne_zero 3 hl1_ne)) hf2P0_ne
    have hD_ne : qcPsi2Q7 .P6 m ≠ 0 := by
      unfold qcPsi2Q7; dsimp only; change ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0
      rw [hp2N, hp2D, show ev ((diskSpec .P6).xPS - (diskSpec .P6).yPS - (diskSpec .P6).zPS) = (7 * m) ^ 1 * ev qXmYmZ from hxmyz_ev]
      simp only [PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hg5_ne (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqXmYmZ_ne)))
        (mul_ne_zero (mul_ne_zero hf4_ne hxmz_ne) hz_ne)
    rw [← log7_inv, ← log7_mul (inv_ne_zero hA_ne) hB_ne, ← log7_mul (mul_ne_zero (inv_ne_zero hA_ne) hB_ne) hD_ne]
    congr 1; unfold qcPsi2Q7; dsimp only
    change (((ev (Stage2.evalV 3 fA3 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7]))⁻¹ * _ *
      (((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) = _
    rw [hp2N, hp2D, show ev (Stage2.evalV 3 fA3 _ _ _) = (7 * m) ^ 1 * ev q3Q from h3Q_ev,
      show ev ((diskSpec .P6).xPS - (diskSpec .P6).yPS - (diskSpec .P6).zPS) = (7 * m) ^ 1 * ev qXmYmZ from hxmyz_ev]
    simp only [pU2, qU2, map_neg, map_mul, PadicInt.coe_neg, PadicInt.coe_mul, PadicInt.coe_pow]
    exact (by
      intro v7m vl1 vf2Q vf2P0 vq3Q vf3P0 vg5 vf4 vxmz vz vqXmYmZ
        (h1 : v7m ≠ 0) (h2 : vl1 ≠ 0) (h3 : vf2Q ≠ 0) (h4 : vf2P0 ≠ 0) (h5 : vq3Q ≠ 0) (h6 : vf3P0 ≠ 0)
        (h7 : vg5 ≠ 0) (h8 : vf4 ≠ 0) (h9 : vxmz ≠ 0) (h10 : vz ≠ 0) (h11 : vqXmYmZ ≠ 0)
      field_simp :
      ∀ (v7m vl1 vf2Q vf2P0 vq3Q vf3P0 vg5 vf4 vxmz vz vqXmYmZ : ℚ_[7]),
        v7m ≠ 0 → vl1 ≠ 0 → vf2Q ≠ 0 → vf2P0 ≠ 0 → vq3Q ≠ 0 → vf3P0 ≠ 0 →
        vg5 ≠ 0 → vf4 ≠ 0 → vxmz ≠ 0 → vz ≠ 0 → vqXmYmZ ≠ 0 →
        (((v7m ^ 1 * vq3Q) / vl1 ^ 3 / vf3P0)⁻¹) * (vf2Q / vl1 ^ 3 / vf2P0) *
        ((-(vg5 * (v7m ^ 1 * vqXmYmZ))) / (vf4 * vxmz * vz)) =
        (-(vf3P0 * vf2Q * vg5 * vqXmYmZ)) / (vq3Q * vf2P0 * vf4 * vxmz * vz))
      _ _ _ _ _ _ _ _ _ _ _ h7m_ne hl1_ne hf2Q_ne hf2P0_ne hq3Q_ne hf3P0_ne hg5_ne hf4_ne hxmz_ne hz_ne hqXmYmZ_ne
  dsimp only [ev, p, f2QPS, f2P0PS, f3P0PS, mB2, mB3] at hlog_comb h2' ⊢
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    show rlineWDiv 0 = 0 from rfl, h7LocQ7_zero_right, add_zero, zero_add, Fin.sum_univ_three,
    Nat.cast_one, Int.cast_one, one_mul, Int.cast_ofNat] at h2' ⊢
  rw [show baseAltQ7 (t3P6_B3 0) = baseAltQ7 .P2 from rfl, show baseAltQ7 (t3P6_B3 1) = baseAltQ7 .V0 from rfl,
    show baseAltQ7 (t3P6_B3 2) = baseAltQ7 .V1 from rfl, show baseAltQ7 (t2P6_B3 0) = baseAltQ7 .P4 from rfl,
    show baseAltQ7 (t2P6_B3 1) = baseAltQ7 .V0 from rfl, show baseAltQ7 (t2P6_B3 2) = baseAltQ7 .V2 from rfl] at h2'
  linear_combination h2' - hlog_comb

private lemma p6_g2_mod343
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P6_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P6_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P6_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P6_B3 j)))) ≠ 0)
    (hm4_2 : ∀ j, PadicInt.toZModPow 4 (m0_2 j) = (t2P6_m4 j : ZMod (7 ^ 4)))
    (hs5_2 : ∀ j, toModSer5 (henselRootPSFrom 3 fA2 (t2P6_B3 j) (m0_2 j) (h0_2 j) (h1_2 j)) = t2P6_s5 j)
    (hm4_3 : ∀ j, PadicInt.toZModPow 4 (m0_3 j) = (t3P6_m4 j : ZMod (7 ^ 4)))
    (hs5_3 : ∀ j, toModSer5 (henselRootPSFrom 3 fA3 (t3P6_B3 j) (m0_3 j) (h0_3 j) (h1_3 j)) = t3P6_s5 j)
    (pU2 qU2 : PowerSeries ℤ_[7])
    (hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0)
    (hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0)
    (hpU2_M3 : toModSerN 3 pU2 = p6_pU2_3) (hqU2_M3 : toModSerN 3 qU2 = p6_qU2_3) (mm : ℤ_[7]) :
    let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P6_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : Fin 3 → ℤ_[7] := fun j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P6_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
    mod5To343 (PadicInt.toZModPow 5 (
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P6 mm))) +
      log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) -
      h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .P1) -
      h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .P2) +
      2 * h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .P4) +
      h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .V1) -
      h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .V2) +
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P6 mm) ⟨tinyDiv [(t3P6_B3 j, mB3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P6 mm) ⟨tinyDiv [(t2P6_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩)) =
    p6H2_343 (mod5To343 (PadicInt.toZModPow 5 mm)) := by
  intro mB2 mB3
  have hm3 : ∀ j : Fin 3, mod5To343 (PadicInt.toZModPow 5 (mB3 j)) =
      henselM343 (t3P6_m4 j) (t3P6_s5 j) (mod5To343 (PadicInt.toZModPow 5 mm)) := fun j =>
    mod5To343_hensel_root 3 (t3P6_B3 j) fA3 (m0_3 j) (h0_3 j) (h1_3 j) (t3P6_m4 j) (t3P6_s5 j) (hm4_3 j) (hs5_3 j) mm
  have hm2 : ∀ j : Fin 3, mod5To343 (PadicInt.toZModPow 5 (mB2 j)) =
      henselM343 (t2P6_m4 j) (t2P6_s5 j) (mod5To343 (PadicInt.toZModPow 5 mm)) := fun j =>
    mod5To343_hensel_root 3 (t2P6_B3 j) fA2 (m0_2 j) (h0_2 j) (h1_2 j) (t2P6_m4 j) (t2P6_s5 j) (hm4_2 j) (hs5_2 j) mm
  simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, Fin.sum_univ_three,
    toZModPow5_trueGlobalQ2_disk, mod5To343_globalQ2Disk5,
    mod5To343_log7_unit_div_N3 hpU2_u hqU2_u hpU2_M3 hqU2_M3,
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P6 .P1 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P6 .P2 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P6 .P4 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P6 .V1 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P6 .V2 (by decide) (by decide),
    mod5To343_h7TinyBaseAlt5]
  rw [mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P6 (t3P6_B3 0) (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P6 (t3P6_B3 1) (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P6 (t3P6_B3 2) (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P6 (t2P6_B3 0) (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P6 (t2P6_B3 1) (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P6 (t2P6_B3 2) (by decide) (by decide),
    hm3 0, hm3 1, hm3 2, hm2 0, hm2 1, hm2 2]
  rw [show t3P6_B3 0 = .P2 from rfl, show t3P6_B3 1 = .V0 from rfl, show t3P6_B3 2 = .V1 from rfl,
    show t2P6_B3 0 = .P4 from rfl, show t2P6_B3 1 = .V0 from rfl, show t2P6_B3 2 = .V2 from rfl]
  unfold p6H2_343 p6Base343 p6Tiny343; ring

private lemma p6_S2_series
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P6_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P6_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P6_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P6_B3 j)))) ≠ 0)
    (pU2 qU2 : PowerSeries ℤ_[7])
    (hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0)
    (hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0) :
    let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P6_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P6_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
    let g2 : ℤ_[7] → ℤ_[7] := fun mm =>
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P6 mm))) +
      log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) -
      h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .P1) -
      h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .P2) +
      2 * h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .P4) +
      h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .V1) -
      h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .V2) +
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P6 mm) ⟨tinyDiv [(t3P6_B3 j, mB3 mm j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P6 mm) ⟨tinyDiv [(t2P6_B3 j, mB2 mm j, 0)], degDiv_tinyDiv _⟩
    let C2_0 : ℤ_[7] :=
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P6 0))) +
      log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) -
      h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .P1) -
      h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .P2) +
      2 * h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .P4) +
      h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .V1) -
      h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 .V2) +
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P6) ⟨tinyDiv [(t3P6_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P6) ⟨tinyDiv [(t2P6_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩
    Nonempty { S2 : QcSeries g2 // S2.c 0 = C2_0 } := by
  intro mB2 mB3 g2 C2_0
  let S_t3 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P6 mm) ⟨tinyDiv [(t3P6_B3 j, mB3 mm j, m0_3 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P6, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(t3P6_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P6 (t3P6_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_3 j)
      (henselRootPSFrom 3 fA3 (t3P6_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P6 (t3P6_B3 j) (by fin_cases j <;> decide) (m0_3 j))
  let S_t2 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P6 mm) ⟨tinyDiv [(t2P6_B3 j, mB2 mm j, m0_2 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P6, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(t2P6_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P6 (t2P6_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_2 j)
      (henselRootPSFrom 3 fA2 (t2P6_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P6 (t2P6_B3 j) (by fin_cases j <;> decide) (m0_2 j))
  let S2_var :=
    ((((((((qcSeries_trueGlobalQ2_sub_base .P6).neg.add
      ((QcSeries.ofLog7UnitDiv pU2 qU2 hpU2_u hqU2_u).sub (QcSeries.const (log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])))))).sub
      (qcSeries_tiny_baseAlt_zero .P6 .P1 (by decide))).sub
      (qcSeries_tiny_baseAlt_zero .P6 .P2 (by decide))).add
      ((qcSeries_tiny_baseAlt_zero .P6 .P4 (by decide)).zsmul 2)).add
      (qcSeries_tiny_baseAlt_zero .P6 .V1 (by decide))).sub
      (qcSeries_tiny_baseAlt_zero .P6 .V2 (by decide))).add
      (QcSeries.fin3Sum _ S_t3)).sub (QcSeries.fin3Sum _ S_t2)
  let S2 : QcSeries g2 := ((QcSeries.const C2_0).add S2_var).cast (by
    funext mm; dsimp only [g2, C2_0]
    have hsB : ∀ (B : Disk11) (hB6 : B ≠ .P6) (hB0 : B ≠ .P0),
        h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 B) = h7LocQ7 (baseDiv0Q7 .P6) (baseAltQ7 B) +
        h7LocQ7 ⟨tinyDiv [(.P6, mm, 0)], degDiv_tinyDiv _⟩ (baseAltQ7 B) := fun B hB6 hB0 =>
      h7LocQ7_ptDiv0_split_base_tiny .P6 mm (baseAltQ7 B) (disjoint_ptDiv0Q7_baseAltQ7 .P6 B hB6.symm hB0 0)
        (disjoint_tinyDiv1_baseAltQ7 .P6 B hB6.symm mm 0)
    have hsT : ∀ (B : Disk11) (hB6 : B ≠ .P6) (hB0 : B ≠ .P0) (mB m0 : ℤ_[7]),
        h7LocQ7 (ptDiv0Q7 .P6 mm) ⟨tinyDiv [(B, mB, 0)], degDiv_tinyDiv _⟩ =
        h7LocQ7 (ptDiv0Q7 .P6 mm) ⟨tinyDiv [(B, mB, m0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 (baseDiv0Q7 .P6) ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 ⟨tinyDiv [(.P6, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ := fun B hB6 hB0 mB m0 =>
      h7LocQ7_ptDiv0_tiny_split_m0 .P6 B hB6 hB0 mm mB m0
    simp only [
      hsB .P1 (by decide) (by decide), hsB .P2 (by decide) (by decide), hsB .P4 (by decide) (by decide),
      hsB .V1 (by decide) (by decide), hsB .V2 (by decide) (by decide),
      Fin.sum_univ_three,
      hsT (t3P6_B3 0) (by decide) (by decide) (mB3 mm 0) (m0_3 0),
      hsT (t3P6_B3 1) (by decide) (by decide) (mB3 mm 1) (m0_3 1),
      hsT (t3P6_B3 2) (by decide) (by decide) (mB3 mm 2) (m0_3 2),
      hsT (t2P6_B3 0) (by decide) (by decide) (mB2 mm 0) (m0_2 0),
      hsT (t2P6_B3 1) (by decide) (by decide) (mB2 mm 1) (m0_2 1),
      hsT (t2P6_B3 2) (by decide) (by decide) (mB2 mm 2) (m0_2 2)]
    ring)
  refine ⟨⟨S2, ?_⟩⟩
  change C2_0 + S2_var.c 0 = C2_0
  have hvar0 : S2_var.c 0 = 0 := by
    rw [QcSeries.c0_eq_eval_zero]
    have htz : (⟨tinyDiv [(.P6, (0 : ℤ_[7]), 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 :=
      Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
    have htzB : ∀ (B : Disk11) (x : ℤ_[7]),
        (⟨tinyDiv [(B, x, x)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 := fun B x =>
      Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
    simp only [htz, h7LocQ7_zero_left, sub_self, neg_zero, add_zero, zero_mul, mul_zero,
      Fin.sum_univ_three, htzB, h7LocQ7_zero_right, mB2, mB3]
  rw [hvar0, add_zero]

theorem disk_P6_elim (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2))
    (hHess : qcHessPrim (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2 ≠ 0)
    (hDx : qfDx (diskParam .P6 m).1 (diskParam .P6 m).2.1 (diskParam .P6 m).2.2 ≠ 0)
    (h1 : qcH1 .P6 m T2_div hT2.deg = 0)
    (h2 : qcH2 .P6 m T2_div T3_div hT2.deg hT3.deg = 0) : False := by
  classical
  have hH1_343 := p6_H1_zero m hm T2_div hT2 hHess hDx h1
  rcases t2P6_cert with ⟨vA2, hM2, m0_2, h0_2, h1_2, hfA2_5, hm4_2, hs5_2, _, hfA20_rat, hT2_all⟩
  rcases t3P6_cert with ⟨vA3, hM3, m0_3, h0_3, h1_3, hfA3_5, hm4_3, hs5_3, hfA3_Q2, hfA30_rat, hT3_all⟩
  let fA2 := chowMovingF 0 (t2PwPS .P6 0) vA2 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P6_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P6_b s)) hM2
  let fA3 := chowMovingF 0 (t3PwPS .P6 0) vA3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P6_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P6_b s)) hM3
  rcases toModSer5_coords .P6 with ⟨hx5, hy5, hz5⟩
  have hm0_20 : m0_2 0 = 0 := by
    apply eq_zero_of_evalPS_seven_mul_eq_zero _ (m0_2 0) _ _ (h0_2 0)
    · apply PadicInt.coe_eq_zero.mp
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) .P4)) = 0
      unfold evalV_PS; rw [Stage2.mapV_evalV]
      have hC : Stage2.mapV 3 PowerSeries.constantCoeff (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 PowerSeries.constantCoeff fA2)) =
          Stage2.mapV 3 PowerSeries.constantCoeff fA2 := by funext e; simp [Stage2.mapV]
      rw [hC, Stage2.mapV_evalV, hfA20_rat]
      have hc : algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P4).xPS) = 1 ∧
          algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P4).yPS) = 1 ∧
          algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P4).zPS) = 1 :=
        ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P4).coeff0_coords.1]; simp [diskSpec],
         by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P4).coeff0_coords.2.1]; simp [diskSpec],
         by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P4).coeff0_coords.2.2]; simp [diskSpec]⟩
      rw [hc.1, hc.2.1, hc.2.2, ← map_one (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P6_fA0Q 1 1 1 = 0)
    · rw [← toZMod_comp_toZModPow 5 (by omega)]
      have h5 : toModSer5 (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) .P4) =
          Stage2.evalV 3 (Stage2.mapV 3 modSer5ConstHom t2P6_fA5) (diskX5 .P4) (diskY5 .P4) (diskZ5 .P4) := by
        unfold evalV_PS; rw [Stage2.mapV_evalV, (toModSer5_coords .P4).1, (toModSer5_coords .P4).2.1, (toModSer5_coords .P4).2.2]
        congr 1; funext e
        change toModSer5 (PowerSeries.C (PowerSeries.constantCoeff (fA2 e))) = modSer5ConstHom (t2P6_fA5 e)
        rw [← hfA2_5 e]; apply ModSer5.ext <;> simp [toModSer5, modSer5ConstHom, PowerSeries.coeff_zero_eq_constantCoeff, fA2]
      change mod5To7 (toModSer5 (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) .P4)).c1 ≠ 0
      rw [h5]; decide +kernel
  have hm0_30 : m0_3 0 = 0 := by
    apply eq_zero_of_evalPS_seven_mul_eq_zero _ (m0_3 0) _ _ (h0_3 0)
    · apply PadicInt.coe_eq_zero.mp
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) .P2)) = 0
      unfold evalV_PS; rw [Stage2.mapV_evalV]
      have hC : Stage2.mapV 3 PowerSeries.constantCoeff (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 PowerSeries.constantCoeff fA3)) =
          Stage2.mapV 3 PowerSeries.constantCoeff fA3 := by funext e; simp [Stage2.mapV]
      rw [hC, Stage2.mapV_evalV, hfA30_rat]
      have hc : algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P2).xPS) = 1 ∧
          algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P2).yPS) = 1 ∧
          algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P2).zPS) = 0 :=
        ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P2).coeff0_coords.1]; simp [diskSpec],
         by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P2).coeff0_coords.2.1]; simp [diskSpec],
         by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P2).coeff0_coords.2.2]; simp [diskSpec]⟩
      rw [hc.1, hc.2.1, hc.2.2, ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t3P6_fA0Q 1 1 0 = 0)
    · rw [← toZMod_comp_toZModPow 5 (by omega)]
      have h5 : toModSer5 (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) .P2) =
          Stage2.evalV 3 (Stage2.mapV 3 modSer5ConstHom t3P6_fA5) (diskX5 .P2) (diskY5 .P2) (diskZ5 .P2) := by
        unfold evalV_PS; rw [Stage2.mapV_evalV, (toModSer5_coords .P2).1, (toModSer5_coords .P2).2.1, (toModSer5_coords .P2).2.2]
        congr 1; funext e
        change toModSer5 (PowerSeries.C (PowerSeries.constantCoeff (fA3 e))) = modSer5ConstHom (t3P6_fA5 e)
        rw [← hfA3_5 e]; apply ModSer5.ext <;> simp [toModSer5, modSer5ConstHom, PowerSeries.coeff_zero_eq_constantCoeff, fA3]
      change mod5To7 (toModSer5 (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) .P2)).c1 ≠ 0
      rw [h5]; decide +kernel
  have hf2Q_5 : toModSer5 (Stage2.evalV 3 fA2 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) = p6_f2Q_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P6_fA5 from funext hfA2_5, hx5, hy5, hz5]; decide +kernel
  have hf2P0_5 : toModSer5 (Stage2.evalV 3 fA2 1 0 0) = p6_f2P0_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P6_fA5 from funext hfA2_5, map_one, map_zero]; decide +kernel
  have hf3P0_5 : toModSer5 (Stage2.evalV 3 fA3 1 0 0) = p6_f3P0_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA3 = t3P6_fA5 from funext hfA3_5, map_one, map_zero]; decide +kernel
  have hf3Q_Q2 : toTruncSerQ7Hom 2 (Stage2.evalV 3 fA3 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) = truncSerQToQ7 2 p6_f3Q_Q2 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 (toTruncSerQ7Hom 2) fA3 = Stage2.mapV 3 (truncSerQToQ7 2) t3P6_fAQ from funext hfA3_Q2,
      toTruncSerQ7_P6_2.1, toTruncSerQ7_P6_2.2.1, toTruncSerQ7_P6_2.2.2, ← Stage2.mapV_evalV]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel
  have hf3Q_M5 : toModSerN 5 (Stage2.evalV 3 fA3 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) = p6_f3Q_M5 := by
    have h5 : toModSer5 (Stage2.evalV 3 fA3 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) =
        Stage2.evalV 3 t3P6_fA5 (diskX5 .P6) (diskY5 .P6) (diskZ5 .P6) := by
      rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA3 = t3P6_fA5 from funext hfA3_5, hx5, hy5, hz5]
    rw [toModSerN5_of_toModSer5 h5]; apply modSerN_eq_of_coeff; decide +kernel
  have hg5_5 : toModSer5 (qcG5Prim (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) = p6_g5_5 := by
    simp only [qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hx5, hy5, hz5]; decide +kernel
  have hf4_5 : toModSer5 (qcF4Prim (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS) = p6_f4_5 := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hx5, hy5, hz5]; decide +kernel
  have hxmz_5 : toModSer5 ((diskSpec .P6).xPS - (diskSpec .P6).zPS) = p6_xmz_5 := by simp only [map_sub, hx5, hz5]; decide +kernel
  have hz_5 : toModSer5 (diskSpec .P6).zPS = p6_z_5 := by rw [hz5]; decide +kernel
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p6_f3Q_Q2 hf3Q_Q2 (by decide) p6_f3Q_M5 hf3Q_M5 (by decide) with
    ⟨h3Q_lt, hq3Q_u, hq3Q_M4, hq3Q_c0, h3Q_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p6_xmyz_Q2 p6_xmyz_Q2_eq (by decide) p6_xmyz_M5 p6_xmyz_M5_eq (by decide) with
    ⟨hxmyz_lt, hqXmYmZ_u, hqXmYmZ_M4, hqXmYmZ_c0, hxmyz_ev⟩
  let q3Q := divXPowPS 1 _ h3Q_lt
  let qXmYmZ := divXPowPS 1 _ hxmyz_lt
  let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
  let f2P0PS := Stage2.evalV 3 fA2 1 0 0
  let f3P0PS := Stage2.evalV 3 fA3 1 0 0
  let g5PS := qcG5Prim (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
  let f4PS := qcF4Prim (diskSpec .P6).xPS (diskSpec .P6).yPS (diskSpec .P6).zPS
  let xmzPS := (diskSpec .P6).xPS - (diskSpec .P6).zPS
  let pU2 := -(f3P0PS * f2QPS * g5PS * qXmYmZ)
  let qU2 := q3Q * f2P0PS * f4PS * xmzPS * (diskSpec .P6).zPS
  have hpU2_M3 : toModSerN 3 pU2 = p6_pU2_3 := by
    dsimp only [pU2, f3P0PS, f2QPS, g5PS, qXmYmZ]
    simp only [map_neg, map_mul, toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hf3P0_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hf2Q_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hg5_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 4) hqXmYmZ_M4]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU2_M3 : toModSerN 3 qU2 = p6_qU2_3 := by
    dsimp only [qU2, q3Q, f2P0PS, f4PS, xmzPS]
    simp only [map_mul, toModSerN_trunc_occ (by decide : 3 ≤ 4) hq3Q_M4,
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hf2P0_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hf4_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hxmz_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hz_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU2) = p6_pU2_3.coeff 0 := congrArg (fun s : ModSerN 3 => s.coeff 0) hpU2_M3
    rw [hc]; decide
  have hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU2) = p6_qU2_3.coeff 0 := congrArg (fun s : ModSerN 3 => s.coeff 0) hqU2_M3
    rw [hc]; decide
  let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P6_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
  let mB3 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P6_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
  let g : ℤ_[7] → ℤ_[7] := fun mm =>
    -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P6 mm))) +
    log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) -
    h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .P1) -
    h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .P2) +
    2 * h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .P4) +
    h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .V1) -
    h7LocQ7 (ptDiv0Q7 .P6 mm) (baseAltQ7 .V2) +
    ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P6 mm) ⟨tinyDiv [(t3P6_B3 j, mB3 mm j, 0)], degDiv_tinyDiv _⟩ -
    ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P6 mm) ⟨tinyDiv [(t2P6_B3 j, mB2 mm j, 0)], degDiv_tinyDiv _⟩
  rcases p6_S2_series fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3 pU2 qU2 hpU2_u hqU2_u with ⟨⟨S, hS0⟩⟩
  have hc0 : S.c 0 = 0 := by
    rw [hS0]
    exact p6_c0_zero fA2 fA3 m0_2 m0_3 h0_2 h0_3 hm0_20 hm0_30 hfA20_rat hfA30_rat q3Q qXmYmZ hq3Q_c0 hqXmYmZ_c0
  have hmod343 : ∀ mm : ℤ_[7], mod5To343 (PadicInt.toZModPow 5 (g mm)) = p6H2_343 (mod5To343 (PadicInt.toZModPow 5 mm)) := fun mm =>
    p6_g2_mod343 fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3 hm4_2 hs5_2 hm4_3 hs5_3 pU2 qU2 hpU2_u hqU2_u hpU2_M3 hqU2_M3 mm
  have hg_m : g m = 0 :=
    p6_H2_zero m hm T2_div T3_div hT2 hT3 h2 fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3
      hf2Q_5 hf2P0_5 hf3P0_5 hg5_5 hf4_5 hxmz_5 hz_5 (hT2_all m hm T2_div hT2) (hT3_all m hm T3_div hT3)
      q3Q qXmYmZ hq3Q_u hqXmYmZ_u (h3Q_ev m) (hxmyz_ev m)
  have hgdiff : PadicInt.toZModPow 2 (g 1) - PadicInt.toZModPow 2 (g (-1)) = 7 * (2 * (5 : ZMod (7 ^ 2))) := by
    rw [← mod343To49_toZModPow3 (g 1), ← mod343To49_toZModPow3 (g (-1)),
      ← mod5To343_toZModPow5 (g 1), ← mod5To343_toZModPow5 (g (-1)), hmod343 1, hmod343 (-1),
      p6H2_343_eq_fast, p6H2_343_eq_fast]
    have h1 : mod5To343 (PadicInt.toZModPow 5 (1 : ℤ_[7])) = 1 := by rw [map_one, map_one]
    have hm1 : mod5To343 (PadicInt.toZModPow 5 (-1 : ℤ_[7])) = -1 := by rw [map_neg, map_one, map_neg, map_one]
    rw [h1, hm1]; exact p6_g1_mod49
  let f1 : ℤ_[7] → ℤ_[7] := fun mm => if mm = m then 0 else 1
  exact occupied_elim_direct_mod343 f1 g g S hc0 (fun _ _ h => h.2) p6H1_343 p6H2_343
    (fun mm _ h0 => by
      have heq : mm = m := by by_contra hne; simp [f1, hne] at h0
      subst heq; exact hH1_343)
    (fun mm _ h0 => by rw [← hmod343 mm, h0, map_zero, map_zero])
    p6_uniq_mod343 5 (by decide) hgdiff m hm ⟨by simp [f1], hg_m⟩

end BdmtvSplitCartan13.Stage4

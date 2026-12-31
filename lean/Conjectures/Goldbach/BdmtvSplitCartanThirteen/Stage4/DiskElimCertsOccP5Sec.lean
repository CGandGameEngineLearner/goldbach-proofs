import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP5Mov

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied Disk `P5` Secant and Mod-343 Certs
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ### Secant-Line `tanRes` `secP5` (`P5`, `A=P1`, `S1=P3`, `S2=P4`) -/
def secP5_Lsec5 : Stage2.V 1 ModSer5 := Stage2.linFormV1 ⟨1, 9337, 10490, 9148, 5694⟩ ⟨0, 0, 0, 0, 0⟩ ⟨16806, 0, 0, 0, 0⟩
def secP5_lsecP0_5 : ModSer5 := ⟨1, 9337, 10490, 9148, 5694⟩
def secP5_ltanA_5 : ModSer5 := ⟨2, 16803, 12036, 11617, 10731⟩
def secP5_s5_1 : ModSer5 := ⟨0, 1867, 14340, 6443, 10409⟩
def secP5_s5_2 : ModSer5 := ⟨0, 13072, 13441, 4200, 3742⟩
lemma secP5_hLsec5 (e : Stage2.ReducedMon 1) :
    toModSer5 (secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0)
      (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS e) = secP5_Lsec5 e := by
  rcases toModSer5_coords .P5 with ⟨hx, hy, hz⟩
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
  unfold secLineV1 secP5_Lsec5
  rw [show toModSer5 (Stage2.linFormV1 _ _ _ e) = Stage2.linFormV1 (toModSer5 _) (toModSer5 _) (toModSer5 _) e from congrFun (mapV_linFormV1 toModSer5 _ _ _) e]
  simp only [map_sub, map_mul, hA.1, hA.2.1, hA.2.2, hx, hy, hz]; revert e; decide +kernel
lemma secP5_hlsecP0 :
    toModSer5 ((PowerSeries.C (diskSpec .P1).y0) * (diskSpec .P5).zPS - (PowerSeries.C (diskSpec .P1).z0) * (diskSpec .P5).yPS) = secP5_lsecP0_5 := by
  rcases toModSer5_coords .P5 with ⟨_, hy, hz⟩
  have hyA : toModSer5 (PowerSeries.C (diskSpec .P1).y0) = ModSer5.ofConst (diskY5 .P1).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P1).2.1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P1).coeff0_coords.2.1] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  have hzA : toModSer5 (PowerSeries.C (diskSpec .P1).z0) = ModSer5.ofConst (diskZ5 .P1).c0 := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P1).2.2
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 _) = _ at h0; rw [(diskSpec .P1).coeff0_coords.2.2] at h0
    apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, h0]
  simp only [map_sub, map_mul, hyA, hzA, hy, hz]; decide +kernel
lemma secP5_hltanA :
    toModSer5 ((PowerSeries.C (diskSpec .P1).x0) * qfDx (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS +
      (PowerSeries.C (diskSpec .P1).y0) * qfDy (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS +
      (PowerSeries.C (diskSpec .P1).z0) * qfDz (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = secP5_ltanA_5 := by
  rcases toModSer5_coords .P5 with ⟨hx, hy, hz⟩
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
theorem secP5_cert :
    let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0) (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS
    ∃ (m0_1 m0_2 : ℤ_[7])
      (h0_1 : evalPS (7 * m0_1) (dvd_mul_right 7 m0_1) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P3) = 0)
      (h1_1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_1 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P3))) ≠ 0)
      (h0_2 : evalPS (7 * m0_2) (dvd_mul_right 7 m0_2) (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P4) = 0)
      (h1_2 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0_2 (evalV_PS 1 (Stage2.mapV 1 PowerSeries.constantCoeff LsecPS) .P4))) ≠ 0),
      PadicInt.toZModPow 4 m0_1 = (0 : ZMod (7 ^ 4)) ∧
      PadicInt.toZModPow 4 m0_2 = (0 : ZMod (7 ^ 4)) ∧
      toModSer5 (henselRootPSFrom 1 LsecPS .P3 m0_1 h0_1 h1_1) = secP5_s5_1 ∧
      toModSer5 (henselRootPSFrom 1 LsecPS .P4 m0_2 h0_2 h1_2) = secP5_s5_2 ∧
      ∀ (m : ℤ_[7]),
        (qcHessPrim (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 : ℚ_[7]) ≠ 0 →
        (qfDx (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 : ℚ_[7]) ≠ 0 →
        let m1 := m0_1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P3 m0_1 h0_1 h1_1)
        let m2 := m0_2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P4 m0_2 h0_2 h1_2)
        let p := diskParam .P5 m
        let lsecP0m := (diskSpec .P1).y0 * p.2.2 - (diskSpec .P1).z0 * p.2.1
        let ltanAm := (diskSpec .P1).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P1).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P1).z0 * qfDz p.1 p.2.1 p.2.2
        PadicInt.toZMod lsecP0m ≠ 0 ∧ PadicInt.toZMod ltanAm ≠ 0 ∧
        PadicInt.toZModPow 5 lsecP0m = evalModSer5AtSevenMul secP5_lsecP0_5 (PadicInt.toZModPow 5 m) ∧
        PadicInt.toZModPow 5 ltanAm = evalModSer5AtSevenMul secP5_ltanA_5 (PadicInt.toZModPow 5 m) ∧
        mod5To4 (PadicInt.toZModPow 5 m1) = mod5To4 (henselM5 0 secP5_s5_1 (PadicInt.toZModPow 5 m)) ∧
        mod5To4 (PadicInt.toZModPow 5 m2) = mod5To4 (henselM5 0 secP5_s5_2 (PadicInt.toZModPow 5 m)) ∧
        Disjoint (ptDiv0Q7 .P5 m).1.support (subD0Q7 2 (tanResDivQ7 .P5 m) (degDiv_tanResDivQ7 .P5 m)).1.support ∧
        h7LocQ7 (ptDiv0Q7 .P5 m) (subD0Q7 2 (tanResDivQ7 .P5 m) (degDiv_tanResDivQ7 .P5 m)) =
          log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) / (ltanAm : ℚ_[7]) ^ 2) /
                (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (lsecP0m : ℚ_[7]) ^ 2)) +
          2 * h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 .P1) +
          2 * h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 .P3) + 2 * h7LocQ7 (ptDiv0Q7 .P5 m) ⟨tinyDiv [(.P3, m1, 0)], degDiv_tinyDiv _⟩ +
          2 * h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 .P4) + 2 * h7LocQ7 (ptDiv0Q7 .P5 m) ⟨tinyDiv [(.P4, m2, 0)], degDiv_tinyDiv _⟩ +
          h7LocQ7 (ptDiv0Q7 .P5 m) baseOffsetQ7 :=
  secant_tanRes_cert .P5 .P1 .P3 .P4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    secP5_Lsec5 secP5_hLsec5 secP5_lsecP0_5 secP5_ltanA_5 secP5_hlsecP0 secP5_hltanA
    (by decide) (by decide) (by dsimp only [diskSpec]; decide +kernel)
    0 0 secP5_s5_1 secP5_s5_2 rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def p5_f20Z : Stage2.V 3 ℤ := mkV3 (-2) 0 4 2 (-6) 2 0 (-2) 6 (-4)
def p5_f30Z : Stage2.V 3 ℤ := mkV3 (-69) (-567) 39 1536 1461 141 (-900) (-2208) (-180) (-111)
def p5_A_V2Z : Stage2.V 2 ℤ := fun m =>
  match m.1.1, m.1.2.1, m.1.2.2 with
  | 2, 0, 0 => -1
  | 1, 1, 0 => 1
  | 1, 0, 1 => 1
  | 0, 0, 2 => 1
  | _, _, _ => 0

lemma p5_fA20_divHom (h20_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P5_fA0Q ≠ 0) :
    Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P5_fA0Q) h20_ne =
      RLineF ℚ_[7] 2 + RLineF ℚ_[7] 3 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 := by
  have h1f : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) p5_f20Z) =
      Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P5_fA0Q := by
    funext e; simp only [Stage2.mapV, eq_intCast]
    have hq : ((p5_f20Z e : ℤ) : ℚ) = t2P5_fA0Q e := by revert e; decide +kernel
    simpa using congrArg (Rat.castHom ℚ_[7]) hq
  have hfZ_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) p5_f20Z) ≠ 0 := h1f.symm ▸ h20_ne
  rw [show Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P5_fA0Q) h20_ne = Stage2.divHom 3 _ hfZ_ne by congr 1; exact h1f.symm]
  have hmem := mem_homSpace_occ [2, 3] (by decide) [(.P1, 1), (.P2, 1), (.P3, 1), (.P4, 2), (.P5, 1)] (by decide) p5_f20Z
    (fun l hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · exact RLine_mul_eq_of_int 2 p5_f20Z 1 (by decide) (mkV3 0 0 (-2) 0 (-2) 6 0 0 2 (-4)) (by decide +kernel)
      · rcases List.mem_singleton.mp hl with rfl
        exact RLine_mul_eq_of_int 3 p5_f20Z 1 (by decide) (mkV3 (-2) 2 2 0 (-4) 2 0 0 2 (-2)) (by decide +kernel))
    (fun bk hbk hfQ => by
      rcases List.mem_cons.mp hbk with rfl | hbk
      · exact pt_le_divHom_k1_int .P1 0 1 0 1 (by simpa using rat_coords_P1) p5_f20Z hfQ (by decide)
      rcases List.mem_cons.mp hbk with rfl | hbk
      · exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) p5_f20Z hfQ (by decide)
      rcases List.mem_cons.mp hbk with rfl | hbk
      · exact pt_le_divHom_k1_int .P3 1 0 1 1 (by simp [diskSpec]) p5_f20Z hfQ (by decide)
      rcases List.mem_cons.mp hbk with rfl | hbk
      · exact pt_le_divHom_P4_k2 p5_f20Z hfQ (by decide +kernel)
      rcases List.mem_singleton.mp hbk with rfl
      exact pt_le_divHom_k1_int .P5 1 (-1) 1 1 (by simpa using rat_coords_P5) p5_f20Z hfQ (by decide)) hfZ_ne
  have hle : RLineF ℚ_[7] 2 + RLineF ℚ_[7] 3 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 ≤ Stage2.divHom 3 _ hfZ_ne := by
    convert hmem using 1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_zsmul]; abel
  exact (Stage2.eq_of_le_of_degDiv_eq hle (by
    simp only [RLineF, map_add, map_sub, map_zsmul, Stage2.degDiv_single, Stage2.placeDeg_ptPlace, Stage2.degDiv_divHom, smul_eq_mul]; norm_num)).symm

lemma padic_no_sqrt3 (t : ℚ_[7]) : t ^ 2 ≠ 3 := by
  intro ht
  have h3n : ‖(3 : ℚ_[7])‖ ≤ 1 := by
    have h3 : (3 : ℚ_[7]) = ((3 : ℤ_[7]) : ℚ_[7]) := by
      change (3 : ℚ_[7]) = algebraMap ℤ_[7] ℚ_[7] 3; rw [map_ofNat]
    rw [h3]; exact PadicInt.norm_le_one (3 : ℤ_[7])
  have htn : ‖t‖ ≤ 1 := by
    by_contra hlt; push Not at hlt
    have h1 : (1 : ℝ) < ‖t‖ ^ 2 := by nlinarith
    rw [← norm_pow, ht] at h1; linarith
  let tZ : ℤ_[7] := ⟨t, htn⟩
  have htZ : tZ ^ 2 = (3 : ℤ_[7]) := Subtype.ext (by
    change (tZ : ℚ_[7]) ^ 2 = algebraMap ℤ_[7] ℚ_[7] 3
    rw [map_ofNat]; exact ht)
  have hmod : (PadicInt.toZMod tZ) ^ 2 = (3 : ZMod 7) := by
    rw [← map_pow, htZ, map_ofNat]
  have hno : ∀ u : ZMod 7, u ^ 2 ≠ 3 := by decide
  exact hno (PadicInt.toZMod tZ) hmod

lemma mulV_lin3_eq {R : Type*} [CommRing R] (a1 b1 c1 a2 b2 c2 a3 b3 c3 : R) :
    Stage2.mulV 1 2 (Stage2.linFormV1 a1 b1 c1)
      (Stage2.mulV 1 1 (Stage2.linFormV1 a2 b2 c2) (Stage2.linFormV1 a3 b3 c3)) =
    mkV3 (a1 * a2 * a3)
      (a1 * a2 * b3 + a1 * b2 * a3 + b1 * a2 * a3)
      (a1 * a2 * c3 + a1 * c2 * a3 + c1 * a2 * a3)
      (a1 * b2 * b3 + b1 * a2 * b3 + b1 * b2 * a3)
      (a1 * b2 * c3 + a1 * c2 * b3 + b1 * a2 * c3 + b1 * c2 * a3 + c1 * a2 * b3 + c1 * b2 * a3)
      (a1 * c2 * c3 + c1 * a2 * c3 + c1 * c2 * a3)
      (b1 * b2 * b3)
      (b1 * b2 * c3 + b1 * c2 * b3 + c1 * b2 * b3)
      (b1 * c2 * c3 + c1 * b2 * c3 + c1 * c2 * b3)
      (c1 * c2 * c3) := by
  apply Stage2.toQfHomRing_injective 3
  have hsm : ∀ (r : R) (p : MvPolynomial (Fin 3) R), r • Stage2.qfHomMk R p = Stage2.qfHomMk R (MvPolynomial.C r * p) := fun r p => by
    rw [← map_smul, MvPolynomial.smul_eq_C_mul]
  have hlin_hom : ∀ (a b c : R), Stage2.toQfHomRing 1 (Stage2.linFormV1 a b c) =
      Stage2.qfHomMk R (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 2) := fun a b c => by
    rw [Stage2.linFormV1, map_add, map_add, map_smul, map_smul, map_smul,
      Stage2.toQfHomRing_monToV (by decide : 1 + 0 + 0 = 1),
      Stage2.toQfHomRing_monToV (by decide : 0 + 1 + 0 = 1),
      Stage2.toQfHomRing_monToV (by decide : 0 + 0 + 1 = 1),
      hsm, hsm, hsm, ← map_add, ← map_add]
    exact congrArg (Stage2.qfHomMk R) (by simp only [Stage2.monXYZ, pow_one, pow_zero, mul_one, one_mul])
  have hmk3_eq : ∀ (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : R),
      mkV3 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 =
      d0 • Stage2.monToV 3 3 0 0 + d1 • Stage2.monToV 3 2 1 0 + d2 • Stage2.monToV 3 2 0 1 +
      d3 • Stage2.monToV 3 1 2 0 + d4 • Stage2.monToV 3 1 1 1 + d5 • Stage2.monToV 3 1 0 2 +
      d6 • Stage2.monToV 3 0 3 0 + d7 • Stage2.monToV 3 0 2 1 + d8 • Stage2.monToV 3 0 1 2 +
      d9 • Stage2.monToV 3 0 0 3 := fun d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 => by
    funext m
    have hm1 : ∀ (a b c : ℕ) (h : ¬ (3 ≤ a ∧ 1 ≤ c)),
        Stage2.monToV 3 (R := R) a b c m = if (a, b, c) = m.1 then 1 else 0 := fun a b c h => by
      change (Stage2.redMonCoeff a b c m.1 : R) = _
      rw [Stage2.redMonCoeff_of_reduced h m.1]; split_ifs <;> simp
    rcases m with ⟨⟨i, j, k⟩, hm⟩
    rcases reducedMon3_cases ⟨(i, j, k), hm⟩ with h | h | h | h | h | h | h | h | h | h <;>
      (injection h with ha hb; injection hb with hb hc; subst ha; subst hb; subst hc) <;>
      (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mkV3,
        hm1 3 0 0 (by omega), hm1 2 1 0 (by omega), hm1 2 0 1 (by omega), hm1 1 2 0 (by omega),
        hm1 1 1 1 (by omega), hm1 1 0 2 (by omega), hm1 0 3 0 (by omega), hm1 0 2 1 (by omega),
        hm1 0 1 2 (by omega), hm1 0 0 3 (by omega)]; simp)
  rw [hmk3_eq]
  have hL : Stage2.toQfHomRing 3 (Stage2.mulV 1 2 (Stage2.linFormV1 a1 b1 c1)
      (Stage2.mulV 1 1 (Stage2.linFormV1 a2 b2 c2) (Stage2.linFormV1 a3 b3 c3))) =
      Stage2.toQfHomRing 1 (Stage2.linFormV1 a1 b1 c1) *
      (Stage2.toQfHomRing 1 (Stage2.linFormV1 a2 b2 c2) * Stage2.toQfHomRing 1 (Stage2.linFormV1 a3 b3 c3)) := by
    have h1 := Stage2.toQfHomRing_mulV 1 2 (Stage2.linFormV1 a1 b1 c1)
      (Stage2.mulV 1 1 (Stage2.linFormV1 a2 b2 c2) (Stage2.linFormV1 a3 b3 c3))
    have h2 := Stage2.toQfHomRing_mulV 1 1 (Stage2.linFormV1 a2 b2 c2) (Stage2.linFormV1 a3 b3 c3)
    exact h1.trans (congrArg _ h2)
  rw [hL, hlin_hom, hlin_hom, hlin_hom]
  simp only [map_add, map_smul,
    Stage2.toQfHomRing_monToV (by decide : 3 + 0 + 0 = 3),
    Stage2.toQfHomRing_monToV (by decide : 2 + 1 + 0 = 3),
    Stage2.toQfHomRing_monToV (by decide : 2 + 0 + 1 = 3),
    Stage2.toQfHomRing_monToV (by decide : 1 + 2 + 0 = 3),
    Stage2.toQfHomRing_monToV (by decide : 1 + 1 + 1 = 3),
    Stage2.toQfHomRing_monToV (by decide : 1 + 0 + 2 = 3),
    Stage2.toQfHomRing_monToV (by decide : 0 + 3 + 0 = 3),
    Stage2.toQfHomRing_monToV (by decide : 0 + 2 + 1 = 3),
    Stage2.toQfHomRing_monToV (by decide : 0 + 1 + 2 = 3),
    Stage2.toQfHomRing_monToV (by decide : 0 + 0 + 3 = 3)]
  simp only [← map_mul, hsm, ← map_add]
  exact congrArg (Stage2.qfHomMk R) (by simp only [Stage2.monXYZ, map_add, map_mul]; ring)

lemma p5_fA30_sub_2AP5_divHom (fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_3 : Fin 3 → ℤ_[7])
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P5_B3 j)) = 0)
    (hfA30_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q)
    (h30_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q ≠ 0)
    (hA_ne : Stage2.mapV 2 (Rat.castHom ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℚ) p5_A_V2Z) ≠ 0) :
    Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q) h30_ne -
    (2 : ℤ) • Stage2.divHom 2 (Stage2.mapV 2 (Rat.castHom ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℚ) p5_A_V2Z)) hA_ne =
      RLineF ℚ_[7] 1 -
      (6 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 -
      (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 -
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 +
      ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t3P5_B3 j) (m0_3 j))) 1 := by
  let K := AlgebraicClosure ℚ_[7]
  let φ : ℚ_[7] →+* K := algebraMap ℚ_[7] K
  have h13K : (13 : K) ≠ 0 := by
    have h := φ.injective.ne (show (13 : ℚ_[7]) ≠ 0 by norm_num); simpa using h
  haveI : Fact ((13 : K) ≠ 0) := ⟨h13K⟩
  have hmap_mono : ∀ {D E : Stage2.Div ℚ_[7]}, D ≤ E → Stage2.mapDiv φ D ≤ Stage2.mapDiv φ E := fun h =>
    sub_nonneg.mp (by rw [← map_sub]; exact mapDiv_nonneg φ (sub_nonneg.mpr h))
  have h47f : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) p5_f30Z) =
      (47 : ℚ_[7]) • Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q := by
    funext e; simp only [Pi.smul_apply, smul_eq_mul, Stage2.mapV, eq_intCast]
    have hq : ((p5_f30Z e : ℤ) : ℚ) = 47 * t3P5_fA0Q e := by revert e; decide +kernel
    simpa using congrArg (Rat.castHom ℚ_[7]) hq
  have hf30Z_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) p5_f30Z) ≠ 0 := by
    rw [h47f]; exact smul_ne_zero (by norm_num) h30_ne
  have hdiv30_eq : Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q) h30_ne = Stage2.divHom 3 _ hf30Z_ne := by
    have hs := Stage2.divHom_smul 3 (c := (47 : ℚ_[7])) (by norm_num) h30_ne
    rw [← hs]; congr 1; exact h47f.symm
  have hAZ_eq : Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℤ_[7]) p5_A_V2Z) =
      Stage2.mapV 2 (Rat.castHom ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℚ) p5_A_V2Z) := by funext e; simp [Stage2.mapV]
  have hAZ_ne : Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℤ_[7]) p5_A_V2Z) ≠ 0 := hAZ_eq.symm ▸ hA_ne
  -- Two conjugate geometric points P_1, P_2 = (1 : 1/2 : z_i) over K with 2*z^2 + 2*z - 1 = 0!
  let qP : Polynomial K := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X - 1
  have hdeg_qP : qP.degree ≠ 0 := by
    have hlc : qP.coeff 2 = 2 := by
      simp [qP, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    have hge : (2 : WithBot ℕ) ≤ qP.degree := Polynomial.le_degree_of_ne_zero (by rw [hlc]; norm_num)
    intro h0; rw [h0] at hge; exact absurd hge (by decide)
  rcases IsAlgClosed.exists_root qP hdeg_qP with ⟨z1, hz1_root⟩
  have hz1 : 2 * z1 ^ 2 + 2 * z1 - 1 = 0 := by
    simpa [qP, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using hz1_root
  let z2 : K := -1 - z1
  have hz2 : 2 * z2 ^ 2 + 2 * z2 - 1 = 0 := by dsimp only [z2]; linear_combination hz1
  have hz12 : z1 ≠ z2 := fun h => by
    have h1 : 2 * z1 + 1 = 0 := by dsimp only [z2] at h; linear_combination h
    have h3 : (3 : K) = 0 := by linear_combination (2 * z1 + 1) * h1 - 2 * hz1
    have h3ne : (3 : K) ≠ 0 := by have := φ.injective.ne (show (3 : ℚ_[7]) ≠ 0 by norm_num); simpa using this
    exact h3ne h3
  have hQ_z : ∀ z : K, 2 * z ^ 2 + 2 * z - 1 = 0 → qfPoly (1 : K) ((1 : K) / 2) z = 0 := fun z hz => by
    unfold qfPoly; linear_combination ((4 * z ^ 2 - 6 * z + 1) / 8) * hz
  let P1K : Stage2.QfPoint K := Stage2.mkPt 1 ((1 : K) / 2) z1 (Or.inl one_ne_zero) (hQ_z z1 hz1)
  let P2K : Stage2.QfPoint K := Stage2.mkPt 1 ((1 : K) / 2) z2 (Or.inl one_ne_zero) (hQ_z z2 hz2)
  have hP12_ne : Stage2.ptPlace P1K ≠ Stage2.ptPlace P2K := fun h => hz12 (by
    have hp := Stage2.ptPlace_injective K h
    rcases Stage2.mkPt_eq_iff.mp hp with ⟨c, _, hx, _, hz⟩
    have hc : c = 1 := by linear_combination -hx
    subst hc; simpa using hz)
  have hP_not_Q7 : ∀ (z : K) (hz : 2 * z ^ 2 + 2 * z - 1 = 0) (P : Stage2.QfPoint ℚ_[7]),
      Stage2.ptPlace (Stage2.mkPt 1 ((1 : K) / 2) z (Or.inl one_ne_zero) (hQ_z z hz)) ≠ Stage2.ptPlace (Stage2.mapPt φ P) := fun z hz P =>
    Quotient.inductionOn P fun p h => by
      have hp := Stage2.ptPlace_injective K h
      rcases Stage2.mkPt_eq_iff.mp hp with ⟨c, _, hx, _, hz_eq⟩
      have hPx : p.x ≠ 0 := fun h0 => by
        have : (1 : K) = 0 := by rw [hx, h0, map_zero, mul_zero]
        exact one_ne_zero this
      have hz_rat : z = φ (p.z / p.x) := by
        have h1 : (1 : K) = c * φ p.x := hx
        have h2 : z = c * φ p.z := hz_eq
        rw [map_div₀]
        have hφx : φ p.x ≠ 0 := φ.injective.ne hPx |> fun e => by simpa using e
        field_simp [hφx]; linear_combination h2 * φ p.x - φ p.z * h1
      have ht3 : (2 * (p.z / p.x) + 1) ^ 2 = (3 : ℚ_[7]) := φ.injective (by
        rw [map_pow, map_add, map_mul, map_ofNat, map_one, map_ofNat, ← hz_rat]
        linear_combination 2 * hz)
      exact padic_no_sqrt3 (2 * (p.z / p.x) + 1) ht3
  have hmap_R1 : Stage2.mapDiv φ (RLineF ℚ_[7] 1) = RLineF K 1 := by
    unfold RLineF
    rw [map_sub, Stage2.mapDiv_divHom φ, Stage2.mapDiv_ptPlace]
    refine congrArg₂ (· - ·) ?_ ?_
    · have hfg : Stage2.mapV 1 φ (goldLine (R := ℚ_[7]) 1) = goldLine (R := K) 1 := by
        funext e; simp [goldLine, Stage2.mapV]
      have hdHc : ∀ {f g : Stage2.V 1 K} (hf : f ≠ 0) (hg : g ≠ 0), f = g → Stage2.divHom 1 f hf = Stage2.divHom 1 g hg := by
        rintro _ _ _ _ rfl; rfl
      exact hdHc _ _ hfg
    · exact congrArg (fun Q => Finsupp.single (Stage2.ptPlace Q) (1 : ℤ)) (by simp [goldBasePt, Stage2.mapPt_P1])
  have hP_not_R1 : ∀ (z : K) (hz : 2 * z ^ 2 + 2 * z - 1 = 0),
      RLineF K 1 (Stage2.ptPlace (Stage2.mkPt 1 ((1 : K) / 2) z (Or.inl one_ne_zero) (hQ_z z hz))) = 0 := fun z hz => by
    have hle : RLineF K 1 ≤ Stage2.divHom 1 (goldLine (R := K) 1) (goldLine_ne_zero 1) := by
      unfold RLineF; intro v; simp only [Finsupp.sub_apply]
      have h0 : (0 : ℤ) ≤ Finsupp.single (Stage2.ptPlace (goldBasePt K 1)) (1 : ℤ) v :=
        (Finsupp.single_nonneg.mpr (by decide : (0 : ℤ) ≤ 1)) v
      omega
    have h0 : Stage2.divHom 1 (goldLine (R := K) 1) (goldLine_ne_zero 1)
        (Stage2.ptPlace (Stage2.mkPt 1 ((1 : K) / 2) z (Or.inl one_ne_zero) (hQ_z z hz))) = 0 := by
      refine le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 1 (goldLine 1) _ 1 ((1 : K) / 2) z _ _).not.mpr ?_))
        (Stage2.divHom_nonneg 1 _ _ _)
      rw [goldLine_eq 1, Stage2.evalV_linFormV1 _ _ _ _ _ _ (hQ_z z hz)]
      intro heq
      have h3z : 3 * z = 1 := by linear_combination -heq
      have h9 : (1 : K) = 0 := by linear_combination -9 * hz + (6 * z + 8) * h3z
      exact one_ne_zero h9
    exact le_antisymm (le_trans (hle _) (le_of_eq h0)) (RLineF_nonneg 1 _)
  -- Step A: Exact divisor of A_P5 over K!
  have hA_K_ne : Stage2.mapV 2 φ (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℤ_[7]) p5_A_V2Z)) ≠ 0 :=
    fun h0 => hAZ_ne (funext fun e => φ.injective (by simpa [Stage2.mapV] using congrFun h0 e))
  have hA_Q7_le : (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 ≤ Stage2.divHom 2 _ hAZ_ne := by
    have hP1 := pt_le_divHom_truncN_d .P1 3 (by omega) wQ5_P1 1 (TruncSerQ.lin 5 0) toTruncSerQ7_P1_5 p5_A_V2Z hAZ_ne (by decide +kernel)
    have hP2 := pt_le_divHom_truncN_d .P2 2 (by omega) 1 (TruncSerQ.lin 5 1) wQ5_P2 toTruncSerQ7_P2_5 p5_A_V2Z hAZ_ne (by decide +kernel)
    have hP5 := pt_le_divHom_truncN_d .P5 1 (by omega) 1 (TruncSerQ.lin 3 (-1)) wQ3_P5 toTruncSerQ7_P5_3 p5_A_V2Z hAZ_ne (by decide +kernel)
    intro v; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases h1 : v = Stage2.ptPlace (diskParamPt .P1 0)
    · subst h1; have h := hP1 (Stage2.ptPlace (diskParamPt .P1 0)); simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      simp only [Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P1 0) ≠ Stage2.ptPlace (diskParamPt .P2 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P1 0) ≠ Stage2.ptPlace (diskParamPt .P5 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases h2 : v = Stage2.ptPlace (diskParamPt .P2 0)
    · subst h2; have h := hP2 (Stage2.ptPlace (diskParamPt .P2 0)); simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .P2 0) ≠ Stage2.ptPlace (diskParamPt .P5 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1)]; omega
    by_cases h5 : v = Stage2.ptPlace (diskParamPt .P5 0)
    · subst h5; have h := hP5 (Stage2.ptPlace (diskParamPt .P5 0)); simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]; omega
    · simp only [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h5, mul_zero, add_zero]
      exact Stage2.divHom_nonneg 2 _ hAZ_ne v
  have hA_ord_Pi : ∀ (z : K) (hz : 2 * z ^ 2 + 2 * z - 1 = 0),
      (1 : ℤ) ≤ Stage2.divHom 2 _ hA_K_ne (Stage2.ptPlace (Stage2.mkPt 1 ((1 : K) / 2) z (Or.inl one_ne_zero) (hQ_z z hz))) := fun z hz => by
    have hpos : (0 : ℤ) < Stage2.divHom 2 _ hA_K_ne (Stage2.ptPlace (Stage2.mkPt 1 ((1 : K) / 2) z (Or.inl one_ne_zero) (hQ_z z hz))) := by
      rw [Stage2.divHom_ptPlace_pos_iff]
      have hev : Stage2.evalV 2 (Stage2.mapV 2 φ (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℤ_[7]) p5_A_V2Z))) (1 : K) ((1 : K) / 2) z =
          -(1 : K) ^ 2 + 1 * ((1 : K) / 2) + 1 * z + z ^ 2 := by
        unfold Stage2.evalV
        rw [show (Finset.univ : Finset (Stage2.ReducedMon 2)) =
          {⟨(2,0,0), by decide⟩, ⟨(1,1,0), by decide⟩, ⟨(1,0,1), by decide⟩, ⟨(0,2,0), by decide⟩, ⟨(0,1,1), by decide⟩, ⟨(0,0,2), by decide⟩} by decide]
        simp [Stage2.mapV, p5_A_V2Z]; ring
      rw [hev]; linear_combination (1 / 2 : K) * hz
    omega
  have hdivA_K : Stage2.mapDiv φ (Stage2.divHom 2 _ hAZ_ne) =
      Stage2.mapDiv φ ((3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
        (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
        Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1) +
      Finsupp.single (Stage2.ptPlace P1K) 1 + Finsupp.single (Stage2.ptPlace P2K) 1 := by
    rw [Stage2.mapDiv_divHom φ]
    have hle_K : Stage2.mapDiv φ ((3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
        (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
        Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1) +
        Finsupp.single (Stage2.ptPlace P1K) 1 + Finsupp.single (Stage2.ptPlace P2K) 1 ≤ Stage2.divHom 2 _ hA_K_ne := by
      have hbase := hmap_mono hA_Q7_le
      rw [Stage2.mapDiv_divHom φ] at hbase
      simp only [map_add, map_zsmul, Stage2.mapDiv_ptPlace] at hbase ⊢
      intro v; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hp1 : v = Stage2.ptPlace P1K
      · subst hp1
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hP12_ne]
        dsimp only [P1K]
        simp only [Finsupp.single_eq_of_ne (hP_not_Q7 z1 hz1 (diskParamPt .P1 0)),
          Finsupp.single_eq_of_ne (hP_not_Q7 z1 hz1 (diskParamPt .P2 0)),
          Finsupp.single_eq_of_ne (hP_not_Q7 z1 hz1 (diskParamPt .P5 0)), mul_zero, add_zero, zero_add]
        exact hA_ord_Pi z1 hz1
      by_cases hp2 : v = Stage2.ptPlace P2K
      · subst hp2
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hP12_ne.symm]
        dsimp only [P2K]
        simp only [Finsupp.single_eq_of_ne (hP_not_Q7 z2 hz2 (diskParamPt .P1 0)),
          Finsupp.single_eq_of_ne (hP_not_Q7 z2 hz2 (diskParamPt .P2 0)),
          Finsupp.single_eq_of_ne (hP_not_Q7 z2 hz2 (diskParamPt .P5 0)), mul_zero, add_zero, zero_add]
        exact hA_ord_Pi z2 hz2
      · simp only [Finsupp.single_eq_of_ne hp1, Finsupp.single_eq_of_ne hp2, add_zero]
        simpa only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using hbase v
    exact (Stage2.eq_of_le_of_degDiv_eq hle_K (by
      simp only [map_add, map_zsmul, Stage2.mapDiv_ptPlace, Stage2.degDiv_single, Stage2.placeDeg_ptPlace, Stage2.degDiv_divHom, smul_eq_mul]; norm_num)).symm
  -- Step B: Exact divisor of f30Z over K (using divHom_v3_ord_ge_two_of_decomp at P1K and P2K)!
  have hf30K_ne : Stage2.mapV 3 φ (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) p5_f30Z)) ≠ 0 :=
    fun h0 => hf30Z_ne (funext fun e => φ.injective (by simpa [Stage2.mapV] using congrFun h0 e))
  have hf30_Q7_le : RLineF ℚ_[7] 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
      ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t3P5_B3 j) (m0_3 j))) 1 ≤ Stage2.divHom 3 _ hf30Z_ne := by
    have hmem := mem_homSpace_occ [1] (by decide) [(.P2, 1), (.P3, 1)] (by decide) p5_f30Z
      (fun l hl => by rcases List.mem_singleton.mp hl with rfl; exact RLine_mul_eq_of_int 1 p5_f30Z 1 (by decide) (mkV3 0 0 231 (-300) (-567) (-168) 300 636 360 (-63)) (by decide +kernel))
      (fun bk hbk hfQ => by
        rcases List.mem_cons.mp hbk with rfl | hbk
        · exact pt_le_divHom_k1_int .P2 1 1 0 1 (by simp [diskSpec]) p5_f30Z hfQ (by decide)
        rcases List.mem_singleton.mp hbk with rfl
        exact pt_le_divHom_k1_int .P3 1 0 1 1 (by simp [diskSpec]) p5_f30Z hfQ (by decide)) hf30Z_ne
    have hV : ∀ j : Fin 3, (1 : ℤ) ≤ Stage2.divHom 3 _ hf30Z_ne (Stage2.ptPlace (diskParamPt (t3P5_B3 j) (m0_3 j))) := fun j => by
      have hpos : (0 : ℤ) < Stage2.divHom 3 _ hf30Z_ne (Stage2.ptPlace (diskParamPt (t3P5_B3 j) (m0_3 j))) := by
        unfold diskParamPt; rw [Stage2.divHom_ptPlace_pos_iff, h47f, Stage2.evalV_smul, ← hfA30_rat]
        have hev : Stage2.evalV 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3))
            (algebraMap ℤ_[7] ℚ_[7] (diskParam (t3P5_B3 j) (m0_3 j)).1)
            (algebraMap ℤ_[7] ℚ_[7] (diskParam (t3P5_B3 j) (m0_3 j)).2.1)
            (algebraMap ℤ_[7] ℚ_[7] (diskParam (t3P5_B3 j) (m0_3 j)).2.2) = 0 := by
          rw [← Stage2.mapV_evalV]
          have h := h0_3 j; unfold evalV_PS at h; rw [Stage2.mapV_evalV] at h
          have hC : Stage2.mapV 3 (evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)))
              (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 PowerSeries.constantCoeff fA3)) =
              Stage2.mapV 3 PowerSeries.constantCoeff fA3 := by funext e; simp [Stage2.mapV, evalPS_C]
          rw [hC] at h
          have h' : Stage2.evalV 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3)
              (diskParam (t3P5_B3 j) (m0_3 j)).1 (diskParam (t3P5_B3 j) (m0_3 j)).2.1 (diskParam (t3P5_B3 j) (m0_3 j)).2.2 = 0 := h
          rw [h', map_zero]
        change (47 : ℚ_[7]) * Stage2.evalV 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3))
            (algebraMap ℤ_[7] ℚ_[7] (diskParam (t3P5_B3 j) (m0_3 j)).1)
            (algebraMap ℤ_[7] ℚ_[7] (diskParam (t3P5_B3 j) (m0_3 j)).2.1)
            (algebraMap ℤ_[7] ℚ_[7] (diskParam (t3P5_B3 j) (m0_3 j)).2.2) = 0
        rw [hev, mul_zero]
      omega
    have hbase : RLineF ℚ_[7] 1 + Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
        Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 ≤ Stage2.divHom 3 _ hf30Z_ne := by
      convert hmem using 1; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_zsmul]; abel
    have hnot : ∀ (B : Disk11) (x : ℤ_[7]), B ≠ .P1 → RLineF ℚ_[7] 1 (Stage2.ptPlace (diskParamPt B x)) = 0 := fun B x _ => by
      simpa using Finsupp.notMem_support_iff.mp (notMem_R_eff_pt [1] ([] : List (Disk11 × ℤ)) B x (by simp))
    intro v; rw [Fin.sum_univ_three]; simp only [Finsupp.add_apply]
    by_cases hv0 : v = Stage2.ptPlace (diskParamPt (t3P5_B3 0) (m0_3 0))
    · subst hv0; rw [show t3P5_B3 0 = .V0 from rfl, show t3P5_B3 1 = .V1 from rfl, show t3P5_B3 2 = .V3 from rfl]
      simp only [hnot .V0 _ (by decide), Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V0 (m0_3 0)) ≠ Stage2.ptPlace (diskParamPt .P2 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V0 (m0_3 0)) ≠ Stage2.ptPlace (diskParamPt .P3 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V0 (m0_3 0)) ≠ Stage2.ptPlace (diskParamPt .V1 (m0_3 1)) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V0 (m0_3 0)) ≠ Stage2.ptPlace (diskParamPt .V3 (m0_3 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1), add_zero, zero_add]; exact hV 0
    by_cases hv1 : v = Stage2.ptPlace (diskParamPt (t3P5_B3 1) (m0_3 1))
    · subst hv1; rw [show t3P5_B3 0 = .V0 from rfl, show t3P5_B3 1 = .V1 from rfl, show t3P5_B3 2 = .V3 from rfl]
      simp only [hnot .V1 _ (by decide), Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V1 (m0_3 1)) ≠ Stage2.ptPlace (diskParamPt .P2 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V1 (m0_3 1)) ≠ Stage2.ptPlace (diskParamPt .P3 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V1 (m0_3 1)) ≠ Stage2.ptPlace (diskParamPt .V0 (m0_3 0)) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V1 (m0_3 1)) ≠ Stage2.ptPlace (diskParamPt .V3 (m0_3 2)) from fun e => by cases (ptPlace_diskParamPt_inj e).1), add_zero, zero_add]; exact hV 1
    by_cases hv2 : v = Stage2.ptPlace (diskParamPt (t3P5_B3 2) (m0_3 2))
    · subst hv2; rw [show t3P5_B3 0 = .V0 from rfl, show t3P5_B3 1 = .V1 from rfl, show t3P5_B3 2 = .V3 from rfl]
      simp only [hnot .V3 _ (by decide), Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V3 (m0_3 2)) ≠ Stage2.ptPlace (diskParamPt .P2 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V3 (m0_3 2)) ≠ Stage2.ptPlace (diskParamPt .P3 0) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V3 (m0_3 2)) ≠ Stage2.ptPlace (diskParamPt .V0 (m0_3 0)) from fun e => by cases (ptPlace_diskParamPt_inj e).1),
        Finsupp.single_eq_of_ne (show Stage2.ptPlace (diskParamPt .V3 (m0_3 2)) ≠ Stage2.ptPlace (diskParamPt .V1 (m0_3 1)) from fun e => by cases (ptPlace_diskParamPt_inj e).1), add_zero, zero_add]; exact hV 2
    · simp only [Finsupp.single_eq_of_ne hv0, Finsupp.single_eq_of_ne hv1, Finsupp.single_eq_of_ne hv2, add_zero]
      simpa only [Finsupp.add_apply] using hbase v
  have hf30_ord2 : ∀ (z : K) (hz : 2 * z ^ 2 + 2 * z - 1 = 0),
      (2 : ℤ) ≤ Stage2.divHom 3 _ hf30K_ne (Stage2.ptPlace (Stage2.mkPt 1 ((1 : K) / 2) z (Or.inl one_ne_zero) (hQ_z z hz))) := fun z hz => by
    refine divHom_v3_ord_ge_two_of_decomp (hQ_z z hz) _ hf30K_ne
      (-564 - 468 * z) (186 - 2208 * z) (-747 - 360 * z) (51 - 333 * z) (-900) (-2208) (-180) (-111) ?_
    dsimp only
    rw [mulV_lin3_eq, mulV_lin3_eq, mulV_lin3_eq, mulV_lin3_eq, mulV_lin3_eq, mulV_lin3_eq, mulV_lin3_eq, mulV_lin3_eq]
    funext m
    rcases m with ⟨⟨a, b, c⟩, hm⟩
    rcases reducedMon3_cases ⟨(a, b, c), hm⟩ with h | h | h | h | h | h | h | h | h | h <;>
      (injection h with ha hb; injection hb with hb hc; subst ha; subst hb; subst hc) <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Stage2.mapV, p5_f30Z, mkV3,
        qfDx, qfDy, qfDz, map_intCast, map_ofNat, map_neg, eq_intCast]
    · linear_combination (234 * z ^ 2 - 1011 * z + 879 / 2) * hz
    · linear_combination (-702 * z ^ 2 + 558 * z - 153) * hz
    · linear_combination (936 * z ^ 2 - 159 * z - 1563 / 2) * hz
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
  have hdiv30_K : Stage2.mapDiv φ (Stage2.divHom 3 _ hf30Z_ne) =
      Stage2.mapDiv φ (RLineF ℚ_[7] 1 +
        Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
        Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
        ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t3P5_B3 j) (m0_3 j))) 1) +
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace P1K) 1 + (2 : ℤ) • Finsupp.single (Stage2.ptPlace P2K) 1 := by
    rw [Stage2.mapDiv_divHom φ]
    have hle_K : Stage2.mapDiv φ (RLineF ℚ_[7] 1 +
        Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
        Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
        ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (t3P5_B3 j) (m0_3 j))) 1) +
        (2 : ℤ) • Finsupp.single (Stage2.ptPlace P1K) 1 + (2 : ℤ) • Finsupp.single (Stage2.ptPlace P2K) 1 ≤
        Stage2.divHom 3 _ hf30K_ne := by
      have hbase := hmap_mono hf30_Q7_le
      rw [Stage2.mapDiv_divHom φ] at hbase
      simp only [Fin.sum_univ_three, map_add, Stage2.mapDiv_ptPlace, hmap_R1] at hbase ⊢
      intro v; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hp1 : v = Stage2.ptPlace P1K
      · subst hp1
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hP12_ne]
        dsimp only [P1K]
        simp only [hP_not_R1 z1 hz1,
          Finsupp.single_eq_of_ne (hP_not_Q7 z1 hz1 (diskParamPt .P2 0)),
          Finsupp.single_eq_of_ne (hP_not_Q7 z1 hz1 (diskParamPt .P3 0)),
          Finsupp.single_eq_of_ne (hP_not_Q7 z1 hz1 (diskParamPt (t3P5_B3 0) (m0_3 0))),
          Finsupp.single_eq_of_ne (hP_not_Q7 z1 hz1 (diskParamPt (t3P5_B3 1) (m0_3 1))),
          Finsupp.single_eq_of_ne (hP_not_Q7 z1 hz1 (diskParamPt (t3P5_B3 2) (m0_3 2))),
          mul_zero, add_zero, zero_add, mul_one]
        exact hf30_ord2 z1 hz1
      by_cases hp2 : v = Stage2.ptPlace P2K
      · subst hp2
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hP12_ne.symm]
        dsimp only [P2K]
        simp only [hP_not_R1 z2 hz2,
          Finsupp.single_eq_of_ne (hP_not_Q7 z2 hz2 (diskParamPt .P2 0)),
          Finsupp.single_eq_of_ne (hP_not_Q7 z2 hz2 (diskParamPt .P3 0)),
          Finsupp.single_eq_of_ne (hP_not_Q7 z2 hz2 (diskParamPt (t3P5_B3 0) (m0_3 0))),
          Finsupp.single_eq_of_ne (hP_not_Q7 z2 hz2 (diskParamPt (t3P5_B3 1) (m0_3 1))),
          Finsupp.single_eq_of_ne (hP_not_Q7 z2 hz2 (diskParamPt (t3P5_B3 2) (m0_3 2))),
          mul_zero, add_zero, zero_add, mul_one]
        exact hf30_ord2 z2 hz2
      · simp only [Finsupp.single_eq_of_ne hp1, Finsupp.single_eq_of_ne hp2, mul_zero, add_zero]
        simpa only [Finsupp.add_apply] using hbase v
    exact (Stage2.eq_of_le_of_degDiv_eq hle_K (by
      simp only [Fin.sum_univ_three, map_add, map_sub, map_zsmul, RLineF, Stage2.mapDiv_ptPlace,
        Stage2.degDiv_mapDiv, Stage2.degDiv_single, Stage2.placeDeg_ptPlace, Stage2.degDiv_divHom, smul_eq_mul]; norm_num)).symm
  -- Subtract 2 * hdivA_K from hdiv30_K and pull back via Stage2.mapDiv_injective φ!
  rw [hdiv30_eq, divHom_eq_of_eq hAZ_eq.symm hA_ne hAZ_ne]
  apply Stage2.mapDiv_injective φ
  rw [map_sub, map_zsmul, hdiv30_K, hdivA_K]
  simp only [map_add, map_sub, map_zsmul, Fin.sum_univ_three]; abel


lemma p5_uConst_lead
    (h30 : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q ≠ 0)
    (hA : Stage2.mapV 2 (Rat.castHom ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℚ) p5_A_V2Z) ≠ 0)
    (h20 : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P5_fA0Q ≠ 0)
    (hZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 ≠ 0)
    (hY2 : Stage2.mapV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 ≠ 0)
    (hXmZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0)
    (hXmYmZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 ≠ 0) :
    let u :=
      (Stage2.toFuncFieldUnit 3 _ h30) ^ (6 : ℤ) *
      (Stage2.toFuncFieldUnit 2 _ hA) ^ (-12 : ℤ) *
      (Stage2.toFuncFieldUnit 3 _ h20) ^ (-6 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hZ) ^ (-3 : ℤ) *
      (Stage2.toFuncFieldUnit 2 _ hY2) ^ (2 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hXmZ) ^ (16 : ℤ) *
      (Stage2.toFuncFieldUnit 1 _ hXmYmZ) ^ (7 : ℤ)
    Disjoint (Stage2.divFuncRaw u).support (baseDiv0Q7 .P5).1.support ∧
    h7LocQ7 (baseDiv0Q7 .P5) (Stage2.divFunc u) = log7 ((191102976 : ℚ_[7]) / 148035889) := by
  intro u
  have hzP5 : ∀ j : Fin 3, j.1 < 0 → wQ3_P5.coeff j = 0 := by decide
  have hzP5r : wQ3_P5.coeff ⟨0, by decide⟩ = (1 : ℚ) := by decide
  have h30_P5 := hasLeadAt_of_truncQ .P5 1 (TruncSerQ.lin 3 (-1)) wQ3_P5 toTruncSerQ7_P5_3 0 (by decide) 1 (by norm_num) hzP5 hzP5r t3P5_fA0Q h30 0 (by decide) (-486 / 47) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hA_P5 := hasLeadAt_of_truncQ .P5 1 (TruncSerQ.lin 3 (-1)) wQ3_P5 toTruncSerQ7_P5_3 0 (by decide) 1 (by norm_num) hzP5 hzP5r _ hA 1 (by decide) (1 / 3) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h20_P5 := hasLeadAt_of_truncQ .P5 1 (TruncSerQ.lin 3 (-1)) wQ3_P5 toTruncSerQ7_P5_3 0 (by decide) 1 (by norm_num) hzP5 hzP5r t2P5_fA0Q h20 1 (by decide) (8 / 3) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hZ_P5 := hasLeadAt_of_truncQ .P5 1 (TruncSerQ.lin 3 (-1)) wQ3_P5 toTruncSerQ7_P5_3 0 (by decide) 1 (by norm_num) hzP5 hzP5r certLineZ_V1 hZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hY2_P5 := hasLeadAt_of_truncQ .P5 1 (TruncSerQ.lin 3 (-1)) wQ3_P5 toTruncSerQ7_P5_3 0 (by decide) 1 (by norm_num) hzP5 hzP5r certConicY2mXZ_V2 hY2 1 (by decide) (-16 / 9) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmZ_P5 := hasLeadAt_of_truncQ .P5 1 (TruncSerQ.lin 3 (-1)) wQ3_P5 toTruncSerQ7_P5_3 0 (by decide) 1 (by norm_num) hzP5 hzP5r certLineXmZ_V1 hXmZ 1 (by decide) (2 / 9) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmYmZ_P5 := hasLeadAt_of_truncQ .P5 1 (TruncSerQ.lin 3 (-1)) wQ3_P5 toTruncSerQ7_P5_3 0 (by decide) 1 (by norm_num) hzP5 hzP5r certLineXmYmZ_V1 hXmYmZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hzP0 : ∀ j : Fin 4, j.1 < 2 → wQ4_P0.coeff j = 0 := by decide
  have hzP0r : wQ4_P0.coeff ⟨2, by decide⟩ = (1 : ℚ) := by decide
  have h30_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r t3P5_fA0Q h30 0 (by decide) (-69 / 47) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hA_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r _ hA 0 (by decide) (-1) (by norm_num) (by decide +kernel) (by decide +kernel)
  have h20_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r t2P5_fA0Q h20 0 (by decide) (-2) (by norm_num) (by decide +kernel) (by decide +kernel)
  have hZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineZ_V1 hZ 2 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hY2_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certConicY2mXZ_V2 hY2 3 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineXmZ_V1 hXmZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have hXmYmZ_P0 := hasLeadAt_of_truncQ .P0 1 (TruncSerQ.lin 4 0) wQ4_P0 toTruncSerQ7_P0_4 2 (by decide) 1 (by norm_num) hzP0 hzP0r certLineXmYmZ_V1 hXmYmZ 0 (by decide) 1 (by norm_num) (by decide +kernel) (by decide +kernel)
  have huP5 : HasLeadAt .P5 u 0 ((2176782336 : ℚ_[7]) / 10779215329) := by
    convert ((((((h30_P5.zpow 6).mul (hA_P5.zpow (-12))).mul (h20_P5.zpow (-6))).mul (hZ_P5.zpow (-3))).mul (hY2_P5.zpow 2)).mul (hXmZ_P5.zpow 16)).mul (hXmYmZ_P5.zpow 7) using 1
    · norm_num
    · simp only [zpow_neg, zpow_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one]; norm_num
  have huP0 : HasLeadAt .P0 u 0 ((107918163081 : ℚ_[7]) / 689869781056) := by
    convert ((((((h30_P0.zpow 6).mul (hA_P0.zpow (-12))).mul (h20_P0.zpow (-6))).mul (hZ_P0.zpow (-3))).mul (hY2_P0.zpow 2)).mul (hXmZ_P0.zpow 16)).mul (hXmYmZ_P0.zpow 7) using 1
    · norm_num
    · simp only [zpow_neg, zpow_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one]; norm_num
  rcases h7LocQ7_baseDiv0_divFunc_of_hasLeadAt .P5 u _ _ huP5 huP0 with ⟨hd, hl⟩
  refine ⟨hd, ?_⟩
  rw [hl]; congr 1; norm_num

def p5_f2Q_Q2 : TruncSerQ 2 := ⟨![0, ((16 : ℚ) / 3)]⟩
def p5_f2Q_M5 : ModSerN 5 := ⟨![0, 11210, 10092, 7483, 9402]⟩
def p5_f4_Q2 : TruncSerQ 2 := ⟨![0, ((-16 : ℚ) / 9)]⟩
def p5_f4_M5 : ModSerN 5 := ⟨![0, 7468, 10675, 6798, 12496]⟩
def p5_g5_Q2 : TruncSerQ 2 := ⟨![0, 1]⟩
def p5_g5_M5 : ModSerN 5 := ⟨![0, 1, 13487, 126, 3593]⟩
def p5_xmz_Q2 : TruncSerQ 2 := ⟨![0, ((2 : ℚ) / 9)]⟩
def p5_xmz_M5 : ModSerN 5 := ⟨![0, 7470, 6317, 7659, 11113]⟩
def p5_f2P0_5 : ModSer5 := ⟨16805, 16805, 14936, 11844, 9530⟩
def p5_f3Q_5 : ModSer5 := ⟨4996, 8390, 11691, 2590, 13058⟩
def p5_f3P0_5 : ModSer5 := ⟨11084, 11534, 3246, 8134, 5118⟩
def p5_xmyz_5 : ModSer5 := ⟨1, 7469, 6317, 7659, 11113⟩
def p5_z_5 : ModSer5 := ⟨1, 9337, 10490, 9148, 5694⟩
def p5_l1_5 : ModSer5 := ⟨1, 9338, 10490, 9148, 5694⟩
def p5_l0_5 : ModSer5 := ⟨2, 11205, 14663, 10637, 275⟩
def p5_dx_5 : ModSer5 := ⟨16800, 7481, 8178, 1020, 3092⟩
def p5_pU1_3 : ModSerN 3 := ⟨![15185, 8754, 5380]⟩
def p5_qU1_3 : ModSerN 3 := ⟨![11189, 14298, 14820]⟩
def p5_pU2_3 : ModSerN 3 := ⟨![2511, 5574, 154]⟩
def p5_qU2_3 : ModSerN 3 := ⟨![2495, 1669, 5267]⟩

lemma p5_f4_Q2_eq : toTruncSerQ7Hom 2 (qcF4Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = truncSerQToQ7 2 p5_f4_Q2 := by
  have hx := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.1
  have hy := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.2.1
  have hz := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.2.2
  have h : toTruncSerQ7Hom 2 (qcF4Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) =
      truncSerQToQ7 2 (qcF4Prim (TruncSerQ.trunc (by decide : 2 ≤ 3) 1) (TruncSerQ.trunc (by decide : 2 ≤ 3) (TruncSerQ.lin 3 (-1))) (TruncSerQ.trunc (by decide : 2 ≤ 3) wQ3_P5)) := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  rw [h]; congr 1; dsimp only [qcF4Prim]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel

lemma p5_f4_M5_eq : toModSerN 5 (qcF4Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = p5_f4_M5 := by
  rcases toModSer5_coords .P5 with ⟨hx, hy, hz⟩
  have h5 : toModSer5 (qcF4Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = qcF4Prim (diskX5 .P5) (diskY5 .P5) (diskZ5 .P5) := by
    simp only [qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  rw [toModSerN5_of_toModSer5 h5]; apply modSerN_eq_of_coeff; decide +kernel

lemma p5_g5_Q2_eq : toTruncSerQ7Hom 2 (qcG5Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = truncSerQToQ7 2 p5_g5_Q2 := by
  have hx := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.1
  have hy := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.2.1
  have hz := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.2.2
  have h : toTruncSerQ7Hom 2 (qcG5Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) =
      truncSerQToQ7 2 (qcG5Prim (TruncSerQ.trunc (by decide : 2 ≤ 3) 1) (TruncSerQ.trunc (by decide : 2 ≤ 3) (TruncSerQ.lin 3 (-1))) (TruncSerQ.trunc (by decide : 2 ≤ 3) wQ3_P5)) := by
    simp only [qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hx, hy, hz]
  rw [h]; congr 1; dsimp only [qcG5Prim]; simp only [truncSerQ_ofNat]; apply truncSerQ_eq_of_coeff; decide +kernel

lemma p5_g5_M5_eq : toModSerN 5 (qcG5Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = p5_g5_M5 := by
  rcases toModSer5_coords .P5 with ⟨hx, hy, hz⟩
  have h5 : toModSer5 (qcG5Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = qcG5Prim (diskX5 .P5) (diskY5 .P5) (diskZ5 .P5) := by
    simp only [qcG5Prim, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hx, hy, hz]
  rw [toModSerN5_of_toModSer5 h5]; apply modSerN_eq_of_coeff; decide +kernel

lemma p5_xmz_Q2_eq : toTruncSerQ7Hom 2 ((diskSpec .P5).xPS - (diskSpec .P5).zPS) = truncSerQToQ7 2 p5_xmz_Q2 := by
  have hx := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.1
  have hz := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.2.2
  rw [map_sub, hx, hz, ← map_sub]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel

lemma p5_xmz_M5_eq : toModSerN 5 ((diskSpec .P5).xPS - (diskSpec .P5).zPS) = p5_xmz_M5 := by
  rcases toModSer5_coords .P5 with ⟨hx, _, hz⟩
  rw [toModSerN5_of_toModSer5 (show toModSer5 ((diskSpec .P5).xPS - (diskSpec .P5).zPS) = diskX5 .P5 - diskZ5 .P5 by simp only [map_sub, hx, hz])]
  apply modSerN_eq_of_coeff; decide +kernel


def p5Base343 (B : Disk11) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  mod5To343 (h7BaseDiv0BaseAlt5 B .P5) + h7TinyBaseAlt343 B .P5 y

def p5Base343_fast (B : Disk11) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  match B with
  | .P1 => 84 + 14 * y + 245 * y ^ 2
  | .P2 => 70 + 210 * y + 294 * y ^ 2
  | .P3 => 91 + 112 * y + 98 * y ^ 2
  | .P4 => 182 + 105 * y + 294 * y ^ 2
  | .P6 => 140 + 175 * y + 147 * y ^ 2
  | .V0 => 210 + 280 * y + 245 * y ^ 2
  | .V1 => 133 + 70 * y + 245 * y ^ 2
  | .V2 => 0 + 147 * y + 196 * y ^ 2
  | .V3 => 77 + 140 * y + 147 * y ^ 2
  | _ => 0

def p5Tiny343 (B : Disk11) (y yB : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  h7TinyBaseAlt343 .P5 B yB - h7TinyBaseAlt343 .P0 B yB +
  49 * mod5To343 (bidiffMod4 .P5 B).r0.c0 * y * yB

def p5Tiny343_fast (B : Disk11) (y yB : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  (match B with
  | .P1 => (224 * yB + 147 * yB ^ 2) - (14 * yB + 196 * yB ^ 2)
  | .P2 => (238 * yB + 196 * yB ^ 2) - (329 * yB + 0 * yB ^ 2)
  | .P3 => (14 * yB + 0 * yB ^ 2) - (315 * yB + 196 * yB ^ 2)
  | .P4 => (336 * yB + 147 * yB ^ 2) - (91 * yB + 245 * yB ^ 2)
  | .V0 => (168 * yB + 98 * yB ^ 2) - (14 * yB + 196 * yB ^ 2)
  | .V1 => (210 * yB + 196 * yB ^ 2) - (112 * yB + 196 * yB ^ 2)
  | .V3 => (210 * yB + 245 * yB ^ 2) - (49 * yB + 0 * yB ^ 2)
  | _ => 0) + 49 * mod5To343 (bidiffMod4 .P5 B).r0.c0 * y * yB

def p5Off343 (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  mod5To343 (h7BaseDiv0BaseOffset5 .P5) + h7TinyBaseOffset343 .P5 y

def p5Off343_fast (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  315 + 273 * y + 147 * y ^ 2

def p5W343 (k : Fin 3) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  mod5To343 (baseHeightW5 .P5 k) + h7TinyW343 k .P5 y

def p5W343_fast (k : Fin 3) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  match k with
  | 0 => 147 + 98 * y + 245 * y ^ 2
  | 1 => 210 + 231 * y + 245 * y ^ 2
  | 2 => 245 + 287 * y + 49 * y ^ 2

lemma p5Off343_eq (y : ZMod (7 ^ 3)) : p5Off343 y = p5Off343_fast y := by
  unfold p5Off343 p5Off343_fast
  rw [eq_quad343_occ (h7TinyBaseOffset343_quad_occ .P5) 273 147 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseOffset5 .P5) = 315 := by decide +kernel
  rw [hb]; ring

lemma p5W343_0 (y : ZMod (7 ^ 3)) : p5W343 0 y = p5W343_fast 0 y := by
  unfold p5W343 p5W343_fast
  rw [eq_quad343_occ (h7TinyW343_quad_occ 0 .P5) 98 245 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (baseHeightW5 .P5 0) = 147 := by decide +kernel
  rw [hb]; ring

lemma p5W343_1 (y : ZMod (7 ^ 3)) : p5W343 1 y = p5W343_fast 1 y := by
  unfold p5W343 p5W343_fast
  rw [eq_quad343_occ (h7TinyW343_quad_occ 1 .P5) 231 245 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (baseHeightW5 .P5 1) = 210 := by decide +kernel
  rw [hb]; ring

lemma p5W343_2 (y : ZMod (7 ^ 3)) : p5W343 2 y = p5W343_fast 2 y := by
  unfold p5W343 p5W343_fast
  rw [eq_quad343_occ (h7TinyW343_quad_occ 2 .P5) 287 49 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (baseHeightW5 .P5 2) = 245 := by decide +kernel
  rw [hb]; ring

lemma p5Base343_P1 (y : ZMod (7 ^ 3)) : p5Base343 .P1 y = p5Base343_fast .P1 y := by
  unfold p5Base343 p5Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P1 .P5) 14 245 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .P1 .P5) = 84 := by decide +kernel
  rw [hb]; ring

lemma p5Base343_P2 (y : ZMod (7 ^ 3)) : p5Base343 .P2 y = p5Base343_fast .P2 y := by
  unfold p5Base343 p5Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P2 .P5) 210 294 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .P2 .P5) = 70 := by decide +kernel
  rw [hb]; ring

lemma p5Base343_P3 (y : ZMod (7 ^ 3)) : p5Base343 .P3 y = p5Base343_fast .P3 y := by
  unfold p5Base343 p5Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P3 .P5) 112 98 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .P3 .P5) = 91 := by decide +kernel
  rw [hb]; ring

lemma p5Base343_P4 (y : ZMod (7 ^ 3)) : p5Base343 .P4 y = p5Base343_fast .P4 y := by
  unfold p5Base343 p5Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P4 .P5) 105 294 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .P4 .P5) = 182 := by decide +kernel
  rw [hb]; ring

lemma p5Base343_V0 (y : ZMod (7 ^ 3)) : p5Base343 .V0 y = p5Base343_fast .V0 y := by
  unfold p5Base343 p5Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .V0 .P5) 280 245 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .V0 .P5) = 210 := by decide +kernel
  rw [hb]; ring

lemma p5Base343_V1 (y : ZMod (7 ^ 3)) : p5Base343 .V1 y = p5Base343_fast .V1 y := by
  unfold p5Base343 p5Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .V1 .P5) 70 245 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .V1 .P5) = 133 := by decide +kernel
  rw [hb]; ring

lemma p5Base343_V3 (y : ZMod (7 ^ 3)) : p5Base343 .V3 y = p5Base343_fast .V3 y := by
  unfold p5Base343 p5Base343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .V3 .P5) 140 147 (by decide +kernel) (by decide +kernel) y]
  have hb : mod5To343 (h7BaseDiv0BaseAlt5 .V3 .P5) = 77 := by decide +kernel
  rw [hb]; ring

lemma p5Tiny343_P1 (y yB : ZMod (7 ^ 3)) : p5Tiny343 .P1 y yB = p5Tiny343_fast .P1 y yB := by
  unfold p5Tiny343 p5Tiny343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P5 .P1) 224 147 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P0 .P1) 14 196 (by decide +kernel) (by decide +kernel) yB]

lemma p5Tiny343_P2 (y yB : ZMod (7 ^ 3)) : p5Tiny343 .P2 y yB = p5Tiny343_fast .P2 y yB := by
  unfold p5Tiny343 p5Tiny343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P5 .P2) 238 196 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P0 .P2) 329 0 (by decide +kernel) (by decide +kernel) yB]

lemma p5Tiny343_P3 (y yB : ZMod (7 ^ 3)) : p5Tiny343 .P3 y yB = p5Tiny343_fast .P3 y yB := by
  unfold p5Tiny343 p5Tiny343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P5 .P3) 14 0 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P0 .P3) 315 196 (by decide +kernel) (by decide +kernel) yB]

lemma p5Tiny343_P4 (y yB : ZMod (7 ^ 3)) : p5Tiny343 .P4 y yB = p5Tiny343_fast .P4 y yB := by
  unfold p5Tiny343 p5Tiny343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P5 .P4) 336 147 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P0 .P4) 91 245 (by decide +kernel) (by decide +kernel) yB]

lemma p5Tiny343_V0 (y yB : ZMod (7 ^ 3)) : p5Tiny343 .V0 y yB = p5Tiny343_fast .V0 y yB := by
  unfold p5Tiny343 p5Tiny343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P5 .V0) 168 98 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P0 .V0) 14 196 (by decide +kernel) (by decide +kernel) yB]

lemma p5Tiny343_V1 (y yB : ZMod (7 ^ 3)) : p5Tiny343 .V1 y yB = p5Tiny343_fast .V1 y yB := by
  unfold p5Tiny343 p5Tiny343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P5 .V1) 210 196 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P0 .V1) 112 196 (by decide +kernel) (by decide +kernel) yB]

lemma p5Tiny343_V3 (y yB : ZMod (7 ^ 3)) : p5Tiny343 .V3 y yB = p5Tiny343_fast .V3 y yB := by
  unfold p5Tiny343 p5Tiny343_fast
  rw [eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P5 .V3) 210 245 (by decide +kernel) (by decide +kernel) yB,
      eq_quad343_occ (h7TinyBaseAlt343_quad_occ .P0 .V3) 49 0 (by decide +kernel) (by decide +kernel) yB]


def p5H1_343 (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  -globalQ1Disk343 .P5 y +
  log7Mod343 ((mod5To343 (p5_pU1_3.coeff 0) + 7 * mod5To343 (p5_pU1_3.coeff 1) * y + 49 * mod5To343 (p5_pU1_3.coeff 2) * y ^ 2) *
    (mod5To343 (p5_qU1_3.coeff 0) + 7 * mod5To343 (p5_qU1_3.coeff 1) * y + 49 * mod5To343 (p5_qU1_3.coeff 2) * y ^ 2)⁻¹) +
  4 * p5Off343 y - 3 * p5W343 1 y - 3 * p5W343 2 y +
  2 * p5Base343 .P1 y + 3 * p5Base343 .P2 y + 5 * p5Base343 .P3 y - p5Base343 .P4 y +
  3 * (p5Tiny343 .P1 y (henselM343 (t2P5_m4 0) (t2P5_s5 0) y) +
       p5Tiny343 .P2 y (henselM343 (t2P5_m4 1) (t2P5_s5 1) y) +
       p5Tiny343 .P3 y (henselM343 (t2P5_m4 2) (t2P5_s5 2) y)) +
  2 * (p5Tiny343 .P3 y (henselM343 0 secP5_s5_1 y) +
       p5Tiny343 .P4 y (henselM343 0 secP5_s5_2 y))

def p5H1_343_fast (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  -globalQ1Disk343 .P5 y +
  log7Mod343 ((mod5To343 (p5_pU1_3.coeff 0) + 7 * mod5To343 (p5_pU1_3.coeff 1) * y + 49 * mod5To343 (p5_pU1_3.coeff 2) * y ^ 2) *
    (mod5To343 (p5_qU1_3.coeff 0) + 7 * mod5To343 (p5_qU1_3.coeff 1) * y + 49 * mod5To343 (p5_qU1_3.coeff 2) * y ^ 2)⁻¹) +
  4 * p5Off343_fast y - 3 * p5W343_fast 1 y - 3 * p5W343_fast 2 y +
  2 * p5Base343_fast .P1 y + 3 * p5Base343_fast .P2 y + 5 * p5Base343_fast .P3 y - p5Base343_fast .P4 y +
  3 * (p5Tiny343_fast .P1 y (henselM343 (t2P5_m4 0) (t2P5_s5 0) y) +
       p5Tiny343_fast .P2 y (henselM343 (t2P5_m4 1) (t2P5_s5 1) y) +
       p5Tiny343_fast .P3 y (henselM343 (t2P5_m4 2) (t2P5_s5 2) y)) +
  2 * (p5Tiny343_fast .P3 y (henselM343 0 secP5_s5_1 y) +
       p5Tiny343_fast .P4 y (henselM343 0 secP5_s5_2 y))

def p5H2_343 (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  -globalQ2Disk343 .P5 y +
  log7Mod343 ((mod5To343 (p5_pU2_3.coeff 0) + 7 * mod5To343 (p5_pU2_3.coeff 1) * y + 49 * mod5To343 (p5_pU2_3.coeff 2) * y ^ 2) *
    (mod5To343 (p5_qU2_3.coeff 0) + 7 * mod5To343 (p5_qU2_3.coeff 1) * y + 49 * mod5To343 (p5_qU2_3.coeff 2) * y ^ 2)⁻¹) +
  p5Off343 y - p5W343 0 y + p5W343 1 y + p5W343 2 y -
  2 * p5Base343 .P2 y + 2 * p5Base343 .P4 y + p5Base343 .V0 y + p5Base343 .V1 y + p5Base343 .V3 y +
  (p5Tiny343 .V0 y (henselM343 (t3P5_m4 0) (t3P5_s5 0) y) +
   p5Tiny343 .V1 y (henselM343 (t3P5_m4 1) (t3P5_s5 1) y) +
   p5Tiny343 .V3 y (henselM343 (t3P5_m4 2) (t3P5_s5 2) y)) -
  (p5Tiny343 .P1 y (henselM343 (t2P5_m4 0) (t2P5_s5 0) y) +
   p5Tiny343 .P2 y (henselM343 (t2P5_m4 1) (t2P5_s5 1) y) +
   p5Tiny343 .P3 y (henselM343 (t2P5_m4 2) (t2P5_s5 2) y))

def p5H2_343_fast (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  -globalQ2Disk343 .P5 y +
  log7Mod343 ((mod5To343 (p5_pU2_3.coeff 0) + 7 * mod5To343 (p5_pU2_3.coeff 1) * y + 49 * mod5To343 (p5_pU2_3.coeff 2) * y ^ 2) *
    (mod5To343 (p5_qU2_3.coeff 0) + 7 * mod5To343 (p5_qU2_3.coeff 1) * y + 49 * mod5To343 (p5_qU2_3.coeff 2) * y ^ 2)⁻¹) +
  p5Off343_fast y - p5W343_fast 0 y + p5W343_fast 1 y + p5W343_fast 2 y -
  2 * p5Base343_fast .P2 y + 2 * p5Base343_fast .P4 y + p5Base343_fast .V0 y + p5Base343_fast .V1 y + p5Base343_fast .V3 y +
  (p5Tiny343_fast .V0 y (henselM343 (t3P5_m4 0) (t3P5_s5 0) y) +
   p5Tiny343_fast .V1 y (henselM343 (t3P5_m4 1) (t3P5_s5 1) y) +
   p5Tiny343_fast .V3 y (henselM343 (t3P5_m4 2) (t3P5_s5 2) y)) -
  (p5Tiny343_fast .P1 y (henselM343 (t2P5_m4 0) (t2P5_s5 0) y) +
   p5Tiny343_fast .P2 y (henselM343 (t2P5_m4 1) (t2P5_s5 1) y) +
   p5Tiny343_fast .P3 y (henselM343 (t2P5_m4 2) (t2P5_s5 2) y))

lemma p5H1_343_eq_fast (y : ZMod (7 ^ 3)) : p5H1_343 y = p5H1_343_fast y := by
  unfold p5H1_343 p5H1_343_fast
  rw [p5Off343_eq, p5W343_1, p5W343_2, p5Base343_P1, p5Base343_P2, p5Base343_P3, p5Base343_P4,
    p5Tiny343_P1, p5Tiny343_P2, p5Tiny343_P3, p5Tiny343_P3, p5Tiny343_P4]

lemma p5H2_343_eq_fast (y : ZMod (7 ^ 3)) : p5H2_343 y = p5H2_343_fast y := by
  unfold p5H2_343 p5H2_343_fast
  rw [p5Off343_eq, p5W343_0, p5W343_1, p5W343_2, p5Base343_P2, p5Base343_P4, p5Base343_V0, p5Base343_V1, p5Base343_V3,
    p5Tiny343_V0, p5Tiny343_V1, p5Tiny343_V3, p5Tiny343_P1, p5Tiny343_P2, p5Tiny343_P3]

lemma p5_uniq_mod343 (y : ZMod (7 ^ 3)) (h : p5H1_343 y = 0 ∧ 6 * p5H2_343 y = 0) : mod49To7 (mod343To49 y) = 0 := by
  rw [p5H1_343_eq_fast, p5H2_343_eq_fast] at h
  revert y h; decide +kernel

lemma p5_g1_mod49 : mod343To49 (6 * p5H2_343_fast 1) - mod343To49 (6 * p5H2_343_fast (-1)) = 7 * (2 * (1 : ZMod (7 ^ 2))) := by
  decide +kernel

lemma p5_H2_115_ne : 6 * p5H2_343_fast 115 ≠ 0 := by
  decide +kernel

lemma p5_dx_ne_of_H2 (m : ℤ_[7]) (hH2 : 6 * p5H2_343 (mod5To343 (PadicInt.toZModPow 5 m)) = 0) :
    qfDx (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 ≠ 0 := by
  intro h0
  rcases toModSer5_coords .P5 with ⟨hx5, hy5, hz5⟩
  let dxPS := qfDx (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS
  have hdx5 : toModSer5 dxPS = p5_dx_5 := by
    simp only [dxPS, qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat, hx5, hy5, hz5]; decide +kernel
  have hev : evalPS (7 * m) (dvd_mul_right 7 m) dxPS = 0 := by
    have h : evalPS (7 * m) (dvd_mul_right 7 m) dxPS = qfDx (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 := by
      simp only [dxPS, qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
    rw [h, h0]
  have h5z : PadicInt.toZModPow 5 (evalPS (7 * m) (dvd_mul_right 7 m) dxPS) = 0 := by rw [hev, map_zero]
  rw [toZModPow5_evalPS_seven_mul, hdx5] at h5z
  have h4z : mod5To4 (evalModSer5AtSevenMul p5_dx_5 (PadicInt.toZModPow 5 m)) = 0 := by rw [h5z, map_zero]
  have hy_eq : mod5To343 (PadicInt.toZModPow 5 m) = 115 := by
    have hlift : ∀ x : ZMod (7 ^ 5), mod5To4 (evalModSer5AtSevenMul p5_dx_5 x) = 0 → mod5To343 x = 115 := by
      intro x hx
      have hpoly : (16800 + 7481 * 7 * ((mod5To343 x).val : ZMod (7 ^ 4)) +
          8178 * 49 * ((mod5To343 x).val : ZMod (7 ^ 4)) ^ 2 +
          1020 * 343 * ((mod5To343 x).val : ZMod (7 ^ 4)) ^ 3 : ZMod (7 ^ 4)) = 0 := by
        have hker : ∀ u : ZMod (7 ^ 4), mod4To343 u = 0 → (7 : ZMod (7 ^ 4)) * u = 0 := by decide +kernel
        have h1_mod : mod4To343 (mod5To4 x) = mod5To343 x := by
          change (ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 4 by decide) (ZMod (7 ^ 3))).comp
            (ZMod.castHom (show 7 ^ 4 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 4))) x =
            ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) x
          rw [ZMod.castHom_comp]
        have h7d : (7 : ZMod (7 ^ 4)) * (mod5To4 x - ((mod5To343 x).val : ZMod (7 ^ 4))) = 0 :=
          hker _ (by rw [map_sub, h1_mod, map_natCast, ZMod.natCast_zmod_val, sub_self])
        have h7p : (7 : ZMod (7 ^ 4)) * mod5To4 x = (7 : ZMod (7 ^ 4)) * ((mod5To343 x).val : ZMod (7 ^ 4)) := by linear_combination h7d
        have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → (7 : ZMod (7 ^ 4)) ^ k * (mod5To4 x) ^ k = (7 : ZMod (7 ^ 4)) ^ k * ((mod5To343 x).val : ZMod (7 ^ 4)) ^ k := fun k _ _ => by
          rw [← mul_pow, h7p, mul_pow]
        have hx' := hx
        unfold evalModSer5AtSevenMul p5_dx_5 at hx'
        simp only [map_add, map_mul, map_pow, map_ofNat] at hx'
        have h1 := hstep 1 (by omega) (by omega)
        have h2 := hstep 2 (by omega) (by omega)
        have h3 := hstep 3 (by omega) (by omega)
        have h74 : ((7 : ZMod (7 ^ 4)) * mod5To4 x) ^ 4 = 0 := by
          rw [mul_pow, show (7 : ZMod (7 ^ 4)) ^ 4 = 0 by decide, zero_mul]
        rw [h74, mul_zero, add_zero] at hx'
        calc (16800 + 7481 * 7 * ((mod5To343 x).val : ZMod (7 ^ 4)) +
              8178 * 49 * ((mod5To343 x).val : ZMod (7 ^ 4)) ^ 2 +
              1020 * 343 * ((mod5To343 x).val : ZMod (7 ^ 4)) ^ 3 : ZMod (7 ^ 4))
            = 16800 + 7481 * ((7 : ZMod (7 ^ 4)) ^ 1 * ((mod5To343 x).val : ZMod (7 ^ 4)) ^ 1) +
              8178 * ((7 : ZMod (7 ^ 4)) ^ 2 * ((mod5To343 x).val : ZMod (7 ^ 4)) ^ 2) +
              1020 * ((7 : ZMod (7 ^ 4)) ^ 3 * ((mod5To343 x).val : ZMod (7 ^ 4)) ^ 3) := by ring
          _ = 16800 + 7481 * ((7 : ZMod (7 ^ 4)) ^ 1 * (mod5To4 x) ^ 1) +
              8178 * ((7 : ZMod (7 ^ 4)) ^ 2 * (mod5To4 x) ^ 2) +
              1020 * ((7 : ZMod (7 ^ 4)) ^ 3 * (mod5To4 x) ^ 3) := by rw [← h1, ← h2, ← h3]
          _ = 0 := by linear_combination hx'
      have huniq : ∀ y : ZMod (7 ^ 3),
          (16800 + 7481 * 7 * (y.val : ZMod (7 ^ 4)) + 8178 * 49 * (y.val : ZMod (7 ^ 4)) ^ 2 +
            1020 * 343 * (y.val : ZMod (7 ^ 4)) ^ 3 : ZMod (7 ^ 4)) = 0 → y = 115 := by decide +kernel
      exact huniq (mod5To343 x) hpoly
    exact hlift (PadicInt.toZModPow 5 m) h4z
  rw [hy_eq, p5H2_343_eq_fast] at hH2
  exact p5_H2_115_ne hH2

end BdmtvSplitCartan13.Stage4

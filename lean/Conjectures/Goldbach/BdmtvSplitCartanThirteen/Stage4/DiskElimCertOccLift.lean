import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertOccZero

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Lifting, `divXPowPS`, `baseAltQ7` Moves, and `fA(0)` Rational Identification

Compact shared lifting helpers imported by `DiskElimCertsOcc1/2/3`:
1. Extra `TruncSerQ` & `ModSerN` coordinates for `P0, P1, P2, P5, P6`.
2. `toModSer5_of_toModSerN`, `toZMod_evalPS_of_modSerN`, `mod5To49/343_evalPS_seven_mul_N`, `certify_divXPowPS_N`.
3. Collision-free `baseAltQ7` moves for `P1`, `P4` (via `(X - Z)/L1`) and `2 • P2` (via `(X - Y - Z)/L1`).
4. `toModSerN_chowMovingF`, `chowVA_const_eq_rat`, `chowMovingF_const_eq_rat`, and `ptDiv0Q7` splits.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

private lemma toTruncSerQ7_lin_eq_lift {N : ℕ} (c : ℤ_[7]) (p0 : ℚ) (h : (p0 : ℚ_[7]) = (c : ℚ_[7])) :
    toTruncSerQ7Hom N (PowerSeries.C c + PowerSeries.X) = truncSerQToQ7 N (TruncSerQ.lin N p0) := by
  apply TruncSerQ7.ext; funext i; change ((PowerSeries.coeff i.1 (PowerSeries.C c + PowerSeries.X) : ℤ_[7]) : ℚ_[7]) = _
  rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  by_cases h0 : i.1 = 0
  · simp [h0, truncSerQToQ7, TruncSerQ.lin, h]
  · by_cases h1 : i.1 = 1 <;> simp [h0, h1, truncSerQToQ7, TruncSerQ.lin]

/-! ## Section 1: Extra `TruncSerQ` & `ModSerN` Coordinates -/

def wQ6_P1 : TruncSerQ 6 := ⟨![0, 0, -1, 3, 2, -11]⟩
def wQ6_P2 : TruncSerQ 6 := ⟨![0, -1, -2, -7, -33, -168]⟩
def wQ3_P6 : TruncSerQ 3 := ⟨![(3 : ℚ) / 5, (7 : ℚ) / 5, (-1256 : ℚ) / 125]⟩

lemma toTruncSerQ7_P1_6 :
    toTruncSerQ7Hom 6 (diskSpec .P1).xPS = truncSerQToQ7 6 wQ6_P1 ∧
    toTruncSerQ7Hom 6 (diskSpec .P1).yPS = truncSerQToQ7 6 1 ∧
    toTruncSerQ7Hom 6 (diskSpec .P1).zPS = truncSerQToQ7 6 (TruncSerQ.lin 6 0) :=
  ⟨toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 6) (diskSpec .P1) 0 wQ6_P1
     (by simp [wQ6_P1, diskSpec, DiskSpec.w0]) (by dsimp only [diskSpec]; decide +kernel) (by simp [diskSpec]),
   by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW],
   toTruncSerQ7_lin_eq_lift _ 0 (by simp [diskSpec])⟩

lemma toTruncSerQ7_P2_6 :
    toTruncSerQ7Hom 6 (diskSpec .P2).xPS = truncSerQToQ7 6 1 ∧
    toTruncSerQ7Hom 6 (diskSpec .P2).yPS = truncSerQToQ7 6 (TruncSerQ.lin 6 1) ∧
    toTruncSerQ7Hom 6 (diskSpec .P2).zPS = truncSerQToQ7 6 wQ6_P2 :=
  ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW],
   toTruncSerQ7_lin_eq_lift _ 1 (by simp [diskSpec]),
   toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 6) (diskSpec .P2) 1 wQ6_P2
     (by simp [wQ6_P2, diskSpec, DiskSpec.w0]) (by dsimp only [diskSpec]; decide +kernel) (by simp [diskSpec])⟩

lemma toTruncSerQ7_P6_3 :
    toTruncSerQ7Hom 3 (diskSpec .P6).xPS = truncSerQToQ7 3 1 ∧
    toTruncSerQ7Hom 3 (diskSpec .P6).yPS = truncSerQToQ7 3 wQ3_P6 ∧
    toTruncSerQ7Hom 3 (diskSpec .P6).zPS = truncSerQToQ7 3 (TruncSerQ.lin 3 ((2 : ℚ) / 5)) :=
  ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW],
   toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 3) (diskSpec .P6) ((2 : ℚ) / 5) wQ3_P6
     (by simpa [wQ3_P6, DiskSpec.w0, diskSpec] using rat_coords_P6.2.1.symm)
     (by dsimp only [diskSpec]; decide +kernel) (by simpa [diskSpec] using rat_coords_P6.2.2.symm),
   toTruncSerQ7_lin_eq_lift _ ((2 : ℚ) / 5) (by simpa [diskSpec] using rat_coords_P6.2.2.symm)⟩

def w8_P0_occ : ModSerN 8 := ⟨![0, 0, 1, 16806, 3, 16799, 23, 16735]⟩
def w7_P1_occ : ModSerN 7 := ⟨![0, 0, 16806, 3, 2, 16796, 1]⟩
def w7_P2_occ : ModSerN 7 := ⟨![0, 16806, 16805, 16800, 16774, 16639, 15880]⟩
def w6_P5_occ : ModSerN 6 := ⟨![1, 9337, 10490, 9148, 5694, 5205]⟩
def w7_P5_occ : ModSerN 7 := ⟨![1, 9337, 10490, 9148, 5694, 5205, 5865]⟩
def w7_P6_occ : ModSerN 7 := ⟨![3362, 13447, 4427, 1739, 5926, 8435, 14155]⟩

lemma toModSerN8_coords_P0 :
    toModSerN 8 (diskSpec .P0).xPS = (1 : ModSerN 8) ∧
    toModSerN 8 (diskSpec .P0).yPS = ModSerN.lin 8 0 ∧
    toModSerN 8 (diskSpec .P0).zPS = w8_P0_occ := by
  refine ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW], ?_, ?_⟩
  · change toModSerN 8 (PowerSeries.C 0 + PowerSeries.X) = _; rw [toModSerN_C_add_X, map_zero]
  · refine toModSerN_implicitPS_eq (by omega : 0 < 8) (diskSpec .P0) w8_P0_occ (by simp [w8_P0_occ, diskSpec, DiskSpec.w0]) ?_
    change qfPoly 1 (ModSerN.lin 8 (PadicInt.toZModPow 5 0)) w8_P0_occ = 0
    rw [map_zero]; apply ModSerN.ext; funext i; fin_cases i <;> decide +kernel

lemma toModSerN7_coords_P1 :
    toModSerN 7 (diskSpec .P1).xPS = w7_P1_occ ∧
    toModSerN 7 (diskSpec .P1).yPS = (1 : ModSerN 7) ∧
    toModSerN 7 (diskSpec .P1).zPS = ModSerN.lin 7 0 := by
  refine ⟨?_, by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW], ?_⟩
  · refine toModSerN_implicitPS_eq (by omega : 0 < 7) (diskSpec .P1) w7_P1_occ (by simp [w7_P1_occ, diskSpec, DiskSpec.w0]) ?_
    change qfPoly w7_P1_occ 1 (ModSerN.lin 7 (PadicInt.toZModPow 5 0)) = 0
    rw [map_zero]; apply ModSerN.ext; funext i; fin_cases i <;> decide +kernel
  · change toModSerN 7 (PowerSeries.C 0 + PowerSeries.X) = _; rw [toModSerN_C_add_X, map_zero]

lemma toModSerN7_coords_P2 :
    toModSerN 7 (diskSpec .P2).xPS = (1 : ModSerN 7) ∧
    toModSerN 7 (diskSpec .P2).yPS = ModSerN.lin 7 1 ∧
    toModSerN 7 (diskSpec .P2).zPS = w7_P2_occ := by
  refine ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW], ?_, ?_⟩
  · change toModSerN 7 (PowerSeries.C 1 + PowerSeries.X) = _; rw [toModSerN_C_add_X, map_one]
  · refine toModSerN_implicitPS_eq (by omega : 0 < 7) (diskSpec .P2) w7_P2_occ (by simp [w7_P2_occ, diskSpec, DiskSpec.w0]) ?_
    change qfPoly 1 (ModSerN.lin 7 (PadicInt.toZModPow 5 1)) w7_P2_occ = 0
    rw [map_one]; apply ModSerN.ext; funext i; fin_cases i <;> decide +kernel

lemma toModSerN6_coords_P5 :
    toModSerN 6 (diskSpec .P5).xPS = (1 : ModSerN 6) ∧
    toModSerN 6 (diskSpec .P5).yPS = ModSerN.lin 6 16806 ∧
    toModSerN 6 (diskSpec .P5).zPS = w6_P5_occ := by
  have hm1 : PadicInt.toZModPow 5 (-1 : ℤ_[7]) = (16806 : ZMod (7 ^ 5)) := by rw [map_neg, map_one]; decide
  refine ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW], ?_, ?_⟩
  · change toModSerN 6 (PowerSeries.C (-1) + PowerSeries.X) = _; rw [toModSerN_C_add_X, hm1]
  · refine toModSerN_implicitPS_eq (by omega : 0 < 6) (diskSpec .P5) w6_P5_occ (by simp [w6_P5_occ, diskSpec, DiskSpec.w0]) ?_
    change qfPoly 1 (ModSerN.lin 6 (PadicInt.toZModPow 5 (-1))) w6_P5_occ = 0
    rw [hm1]; apply ModSerN.ext; funext i; fin_cases i <;> decide +kernel

lemma toModSerN7_coords_P5 :
    toModSerN 7 (diskSpec .P5).xPS = (1 : ModSerN 7) ∧
    toModSerN 7 (diskSpec .P5).yPS = ModSerN.lin 7 16806 ∧
    toModSerN 7 (diskSpec .P5).zPS = w7_P5_occ := by
  have hm1 : PadicInt.toZModPow 5 (-1 : ℤ_[7]) = (16806 : ZMod (7 ^ 5)) := by rw [map_neg, map_one]; decide
  refine ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW], ?_, ?_⟩
  · change toModSerN 7 (PowerSeries.C (-1) + PowerSeries.X) = _; rw [toModSerN_C_add_X, hm1]
  · refine toModSerN_implicitPS_eq (by omega : 0 < 7) (diskSpec .P5) w7_P5_occ (by simp [w7_P5_occ, diskSpec, DiskSpec.w0]) ?_
    change qfPoly 1 (ModSerN.lin 7 (PadicInt.toZModPow 5 (-1))) w7_P5_occ = 0
    rw [hm1]; apply ModSerN.ext; funext i; fin_cases i <;> decide +kernel

lemma toModSerN7_coords_P6 :
    toModSerN 7 (diskSpec .P6).xPS = (1 : ModSerN 7) ∧
    toModSerN 7 (diskSpec .P6).yPS = w7_P6_occ ∧
    toModSerN 7 (diskSpec .P6).zPS = ModSerN.lin 7 13446 := by
  have hy6 : PadicInt.toZModPow 5 (diskSpec .P6).y0 = (3362 : ZMod (7 ^ 5)) := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P6).2.1
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 (diskSpec .P6).yPS) = _ at h0
    rw [(diskSpec .P6).coeff0_coords.2.1] at h0; exact h0.trans (by decide)
  have hz6 : PadicInt.toZModPow 5 (diskSpec .P6).z0 = (13446 : ZMod (7 ^ 5)) := by
    have h0 := congrArg (fun s : ModSer5 => s.c0) (toModSer5_coords .P6).2.2
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 (diskSpec .P6).zPS) = _ at h0
    rw [(diskSpec .P6).coeff0_coords.2.2] at h0; exact h0.trans (by decide)
  refine ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW], ?_, ?_⟩
  · refine toModSerN_implicitPS_eq (by omega : 0 < 7) (diskSpec .P6) w7_P6_occ
      (by simp only [w7_P6_occ, DiskSpec.w0, diskSpec]; exact hy6.symm) ?_
    change qfPoly 1 w7_P6_occ (ModSerN.lin 7 (PadicInt.toZModPow 5 (diskSpec .P6).z0)) = 0
    rw [hz6]; apply ModSerN.ext; funext i; fin_cases i <;> decide +kernel
  · change toModSerN 7 (PowerSeries.C (diskSpec .P6).z0 + PowerSeries.X) = _; rw [toModSerN_C_add_X, hz6]

/-! ## Section 2: `ModSerN` Evaluators & `divXPowPS` Certifiers -/

lemma toModSer5_of_toModSerN {N : ℕ} (hN : 5 ≤ N) {f : PowerSeries ℤ_[7]} {pN : ModSerN N}
    (h : toModSerN N f = pN) :
    toModSer5 f = ⟨pN.coeff ⟨0, by omega⟩, pN.coeff ⟨1, by omega⟩, pN.coeff ⟨2, by omega⟩,
      pN.coeff ⟨3, by omega⟩, pN.coeff ⟨4, by omega⟩⟩ := by
  have hc : ∀ k (hk : k < N), PadicInt.toZModPow 5 (PowerSeries.coeff k f) = pN.coeff ⟨k, hk⟩ := fun k hk =>
    congrArg (fun s : ModSerN N => s.coeff ⟨k, hk⟩) h
  apply ModSer5.ext <;> exact hc _ (by omega)

lemma toZMod_evalPS_of_modSerN {N : ℕ} (hN : 1 ≤ N) {f : PowerSeries ℤ_[7]} {pN : ModSerN N}
    (h : toModSerN N f = pN) (m : ℤ_[7]) :
    PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) f) = mod5To7 (pN.coeff ⟨0, by omega⟩) := by
  rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
  exact congrArg mod5To7 (congrArg (fun s : ModSerN N => s.coeff ⟨0, by omega⟩) h)

lemma mod5To49_evalPS_seven_mul_N {N : ℕ} (hN : 2 ≤ N) {f : PowerSeries ℤ_[7]} {pN : ModSerN N}
    (h : toModSerN N f = pN) (m : ℤ_[7]) :
    mod5To49 (PadicInt.toZModPow 5 (evalPS (7 * m) (dvd_mul_right 7 m) f)) =
      mod5To49 (pN.coeff ⟨0, by omega⟩) + 7 * mod5To49 (pN.coeff ⟨1, by omega⟩) * mod5To49 (PadicInt.toZModPow 5 m) := by
  have h5 : toModSer5 f = ⟨pN.coeff ⟨0, by omega⟩, pN.coeff ⟨1, by omega⟩,
      PadicInt.toZModPow 5 (PowerSeries.coeff 2 f), PadicInt.toZModPow 5 (PowerSeries.coeff 3 f),
      PadicInt.toZModPow 5 (PowerSeries.coeff 4 f)⟩ := by
    apply ModSer5.ext
    · exact congrArg (fun s : ModSerN N => s.coeff ⟨0, by omega⟩) h
    · exact congrArg (fun s : ModSerN N => s.coeff ⟨1, by omega⟩) h
    · rfl
    · rfl
    · rfl
  exact mod5To49_evalPS_seven_mul f _ h5 m

lemma mod5To343_evalPS_seven_mul_N {N : ℕ} (hN : 3 ≤ N) {f : PowerSeries ℤ_[7]} {pN : ModSerN N}
    (h : toModSerN N f = pN) (m : ℤ_[7]) :
    mod5To343 (PadicInt.toZModPow 5 (evalPS (7 * m) (dvd_mul_right 7 m) f)) =
      mod5To343 (pN.coeff ⟨0, by omega⟩) + 7 * mod5To343 (pN.coeff ⟨1, by omega⟩) * mod5To343 (PadicInt.toZModPow 5 m) +
      49 * mod5To343 (pN.coeff ⟨2, by omega⟩) * (mod5To343 (PadicInt.toZModPow 5 m)) ^ 2 := by
  have h5 : toModSer5 f = ⟨pN.coeff ⟨0, by omega⟩, pN.coeff ⟨1, by omega⟩, pN.coeff ⟨2, by omega⟩,
      PadicInt.toZModPow 5 (PowerSeries.coeff 3 f), PadicInt.toZModPow 5 (PowerSeries.coeff 4 f)⟩ := by
    apply ModSer5.ext
    · exact congrArg (fun s : ModSerN N => s.coeff ⟨0, by omega⟩) h
    · exact congrArg (fun s : ModSerN N => s.coeff ⟨1, by omega⟩) h
    · exact congrArg (fun s : ModSerN N => s.coeff ⟨2, by omega⟩) h
    · rfl
    · rfl
  rw [toZModPow5_evalPS_seven_mul, h5, mod5To343_evalModSer5AtSevenMul]

/-- Universal `divXPowPS` certifier combining `TruncSerQ NQ` vanishing `< k` and `ModSerN (M + k)` quotient! -/
lemma certify_divXPowPS_N {k M NQ : ℕ} (hM : 0 < M) (hkQ : k < NQ) (p : PowerSeries ℤ_[7])
    (pQ : TruncSerQ NQ) (hpQ : toTruncSerQ7Hom NQ p = truncSerQToQ7 NQ pQ)
    (hvan : ∀ j : Fin NQ, j.1 < k → pQ.coeff j = 0)
    (pM : ModSerN (M + k)) (hpM : toModSerN (M + k) p = pM)
    (hu7 : mod5To7 (pM.coeff ⟨k, by omega⟩) ≠ 0) :
    ∃ (hlt : ∀ j < k, PowerSeries.coeff j p = 0),
      let q := divXPowPS k p hlt
      PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0 ∧
      toModSerN M q = ModSerN.divXPow k pM ∧
      ((PowerSeries.constantCoeff q : ℤ_[7]) : ℚ_[7]) = (pQ.coeff ⟨k, hkQ⟩ : ℚ_[7]) ∧
      ∀ m : ℤ_[7], evalPS (7 * m) (dvd_mul_right 7 m) p =
        (7 * m) ^ k * evalPS (7 * m) (dvd_mul_right 7 m) q := by
  have hlt : ∀ j < k, PowerSeries.coeff j p = 0 := fun j hj => by
    apply PadicInt.coe_eq_zero.mp
    have h := congrArg (fun s : TruncSerQ7 NQ => s.coeff ⟨j, by omega⟩) hpQ
    change ((PowerSeries.coeff j p : ℤ_[7]) : ℚ_[7]) = ((pQ.coeff ⟨j, by omega⟩ : ℚ) : ℚ_[7]) at h
    rw [h, hvan ⟨j, by omega⟩ hj, Rat.cast_zero]
  refine ⟨hlt, ?_, ?_, ?_, fun m => evalPS_divXPowPS k p hlt (dvd_mul_right 7 m)⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add, ← toZMod_comp_toZModPow 5 (by omega)]
    have h := congrArg (fun s : ModSerN (M + k) => s.coeff ⟨k, by omega⟩) hpM
    change PadicInt.toZModPow 5 (PowerSeries.coeff k p) = _ at h; rw [h]; exact hu7
  · rw [toModSerN_divXPowPS, hpM]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]
    exact congrArg (fun s : TruncSerQ7 NQ => s.coeff ⟨k, hkQ⟩) hpQ

/-! ## Section 3: Collision-Free `baseAltQ7` Moves (`P1`, `P4`, `2 • P2`) -/

private lemma h7LocQ7_ptDiv0_XmZ_div_L1 (Q : Disk11) (m : ℤ_[7]) (hm : m ≠ 0)
    (hQ : Q = .P1 ∨ Q = .P4) :
    let p := diskParam Q m
    have hXmZ_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0 := fun h0 => by
      have h := Stage2.mapV_evalV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 1 0 0
      rw [h0, Stage2.evalV_zero] at h
      have h1 : Stage2.evalV 1 certLineXmZ_V1 1 0 0 = 1 := by
        unfold certLineXmZ_V1; rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; ring
      rw [h1, map_one] at h; exact one_ne_zero h
    let u := Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1) hXmZ_ne /
             Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne
    Disjoint (Stage2.divFuncRaw u).support (ptDiv0Q7 Q m).1.support ∧
    h7LocQ7 (ptDiv0Q7 Q m) (Stage2.divFunc u) =
      log7 (((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7])) := by
  classical
  intro p hXmZ_ne u
  have hXmZ_Q : Stage2.evalV 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1) (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) =
      ((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    have h1 : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 = Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) := by
      unfold certLineXmZ_V1; rw [mapV_linFormV1]; simp
    rw [h1, Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskParam_coe_qfPoly Q m)]; simp [p]; ring
  have hL1_Q : Stage2.evalV 1 (L1_V1_b ℚ_[7]) (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) =
      ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    unfold L1_V1_b; rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskParam_coe_qfPoly Q m)]; simp [p]
  have hXmZ_Q_ne : ((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => by
    have hpl : Stage2.ptPlace (diskParamPt Q m) ∈ (Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1) hXmZ_ne).support := by
      rw [Finsupp.mem_support_iff]; apply ne_of_gt
      unfold diskParamPt; rw [Stage2.divHom_ptPlace_pos_iff]; exact hXmZ_Q.trans h0
    rw [divHom_XmZ_Q7_occ hXmZ_ne] at hpl
    have hmem : Stage2.ptPlace (diskParamPt Q m) = Stage2.ptPlace (diskParamPt .P1 0) ∨
        Stage2.ptPlace (diskParamPt Q m) = Stage2.ptPlace (diskParamPt .P3 0) ∨
        Stage2.ptPlace (diskParamPt Q m) = Stage2.ptPlace (diskParamPt .P4 0) ∨
        Stage2.ptPlace (diskParamPt Q m) = Stage2.ptPlace (diskParamPt .P5 0) := by
      rcases Finset.mem_union.mp (Finsupp.support_add hpl) with h123 | h5
      · rcases Finset.mem_union.mp (Finsupp.support_add h123) with h13 | h4
        · rcases Finset.mem_union.mp (Finsupp.support_add h13) with h1 | h3
          · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h1))
          · exact Or.inr (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h3)))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h4))))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h5))))
    rcases hQ with rfl | rfl
    · rcases hmem with h | h | h | h
      · exact hm (ptPlace_diskParamPt_inj h).2
      · exact absurd (ptPlace_diskParamPt_inj h).1 (by decide)
      · exact absurd (ptPlace_diskParamPt_inj h).1 (by decide)
      · exact absurd (ptPlace_diskParamPt_inj h).1 (by decide)
    · rcases hmem with h | h | h | h
      · exact absurd (ptPlace_diskParamPt_inj h).1 (by decide)
      · exact absurd (ptPlace_diskParamPt_inj h).1 (by decide)
      · exact hm (ptPlace_diskParamPt_inj h).2
      · exact absurd (ptPlace_diskParamPt_inj h).1 (by decide)
  have hL1_Q_ne : ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := by simpa [p] using diskParam_L1_Q7_ne_occ Q m
  have hordQ : Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u = 0 := by
    have h1 := congrFun (congrArg DFunLike.coe (Stage2.divHomRatio_val 1 _ _ hXmZ_ne L1_V1_Q7_ne)) (Stage2.ptPlace (diskParamPt Q m))
    change Stage2.ordAt _ u = _ at h1; rw [h1, Finsupp.sub_apply]
    have ha : Stage2.divHom 1 _ hXmZ_ne (Stage2.ptPlace (diskParamPt Q m)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 1 _ hXmZ_ne _ _ _ (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)).not.mpr
        (hXmZ_Q.symm ▸ hXmZ_Q_ne))) (Stage2.divHom_nonneg 1 _ _ _)
    have hb : Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne (Stage2.ptPlace (diskParamPt Q m)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 1 _ L1_V1_Q7_ne _ _ _ (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)).not.mpr
        (hL1_Q.symm ▸ hL1_Q_ne))) (Stage2.divHom_nonneg 1 _ _ _)
    rw [ha, hb, sub_self]
  have hQ0 : qfPoly (1 : ℚ_[7]) 0 0 = 0 := by unfold qfPoly; ring
  have hne0 : (1 : ℚ_[7]) ≠ 0 ∨ (0 : ℚ_[7]) ≠ 0 ∨ (0 : ℚ_[7]) ≠ 0 := Or.inl one_ne_zero
  have hP0_eq : Stage2.Place.inf .P0 = Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0) := by rw [← Stage2.ptPlace_P0]; rfl
  have hXmZ_0 : Stage2.evalV 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1) (1 : ℚ_[7]) 0 0 = 1 := by
    have h1 : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 = Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) := by
      unfold certLineXmZ_V1; rw [mapV_linFormV1]; simp
    rw [h1, Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ0]; ring
  have hL1_0 : Stage2.evalV 1 (L1_V1_b ℚ_[7]) (1 : ℚ_[7]) 0 0 = 1 := by
    unfold L1_V1_b; rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ0]; ring
  have hord0 : Stage2.ordAt (Stage2.Place.inf .P0) u = 0 := by
    rw [hP0_eq]
    have h1 := congrFun (congrArg DFunLike.coe (Stage2.divHomRatio_val 1 _ _ hXmZ_ne L1_V1_Q7_ne)) (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0))
    change Stage2.ordAt _ u = _ at h1; rw [h1, Finsupp.sub_apply]
    have ha : Stage2.divHom 1 _ hXmZ_ne (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 1 _ hXmZ_ne 1 0 0 hne0 hQ0).not.mpr (hXmZ_0.symm ▸ one_ne_zero))) (Stage2.divHom_nonneg 1 _ _ _)
    have hb : Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 1 _ L1_V1_Q7_ne 1 0 0 hne0 hQ0).not.mpr (hL1_0.symm ▸ one_ne_zero))) (Stage2.divHom_nonneg 1 _ _ _)
    rw [ha, hb, sub_self]
  have hnrQ : Stage2.normRes (Stage2.ptPlace (diskParamPt Q m)) u.val =
      ((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    change Stage2.normRes _ (Stage2.toFuncField 1 _ / Stage2.toFuncField 1 _) = _
    unfold diskParamPt; rw [Stage2.normRes_ptPlace_divHomRatio _ _ (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m) (hL1_Q.symm ▸ hL1_Q_ne), hXmZ_Q, hL1_Q]
  have hnr0 : Stage2.normRes (Stage2.Place.inf .P0) u.val = 1 := by
    rw [hP0_eq]; change Stage2.normRes _ (Stage2.toFuncField 1 _ / Stage2.toFuncField 1 _) = _
    rw [Stage2.normRes_ptPlace_divHomRatio _ _ hne0 hQ0 (hL1_0.symm ▸ one_ne_zero), hXmZ_0, hL1_0, div_one]
  rcases h7LocQ7_ptDiv0_divFunc_of_normRes Q m u hordQ hord0 with ⟨hdu, hvu⟩
  rw [hnrQ, hnr0, div_one] at hvu; exact ⟨hdu, hvu⟩

/-- Exact `baseAltQ7 .P1` move via `(X - Z) / L1`: eliminates `P1` self-collision on `P1`! -/
lemma h7LocQ7_ptDiv0_baseAlt_P1_move (m : ℤ_[7]) (hm : m ≠ 0) :
    let p := diskParam .P1 m
    Disjoint (ptDiv0Q7 .P1 m).1.support (baseAltQ7 .P1).1.support ∧
    h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P1) =
      log7 (((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7])) -
      h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P3) -
      h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P4) -
      h7LocQ7 (ptDiv0Q7 .P1 m) (baseAltQ7 .P5) -
      h7LocQ7 (ptDiv0Q7 .P1 m) baseOffsetQ7 := by
  classical
  rcases h7LocQ7_ptDiv0_XmZ_div_L1 .P1 m hm (Or.inl rfl) with ⟨hdu, hvu⟩
  have hXmZ_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 1 0 0
    rw [h0, Stage2.evalV_zero] at h
    have h1 : Stage2.evalV 1 certLineXmZ_V1 1 0 0 = 1 := by
      unfold certLineXmZ_V1; rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; ring
    rw [h1, map_one] at h; exact one_ne_zero h
  let u := Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1) hXmZ_ne /
           Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne
  have heq : baseAltQ7 .P1 = Stage2.divFunc u - baseAltQ7 .P3 - baseAltQ7 .P4 - baseAltQ7 .P5 - baseOffsetQ7 := by
    apply Subtype.ext
    have hdiv_u : (Stage2.divFunc u).1 = Stage2.divHom 1 _ hXmZ_ne - Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne :=
      Stage2.divHomRatio_val 1 _ _ hXmZ_ne L1_V1_Q7_ne
    have hdivL1 : Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne = D0_altQ7 + RLineF ℚ_[7] 0 := by unfold D0_altQ7; abel
    change Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 - D0_altQ7 =
      (Stage2.divFunc u).1 - (Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 - D0_altQ7) -
      (Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 - D0_altQ7) -
      (Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 - D0_altQ7) - ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0)
    rw [hdiv_u, divHom_XmZ_Q7_occ hXmZ_ne, hdivL1]
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  have d3 := disjoint_ptDiv0Q7_baseAltQ7 .P1 .P3 (by decide) (by decide) m
  have d4 := disjoint_ptDiv0Q7_baseAltQ7 .P1 .P4 (by decide) (by decide) m
  have d5 := disjoint_ptDiv0Q7_baseAltQ7 .P1 .P5 (by decide) (by decide) m
  have dO := disjoint_ptDiv0Q7_baseOffsetQ7 .P1 m
  have da := disjoint_support_sub hdu.symm d3
  have db := disjoint_support_sub da d4
  have dc := disjoint_support_sub db d5
  refine ⟨heq.symm ▸ disjoint_support_sub dc dO, ?_⟩
  rw [heq, h7LocQ7_sub_right dc dO, h7LocQ7_sub_right db d5, h7LocQ7_sub_right da d4, h7LocQ7_sub_right hdu.symm d3, hvu]

/-- Exact `baseAltQ7 .P4` move via `(X - Z) / L1`: eliminates `P4` self-collision on `P4`! -/
lemma h7LocQ7_ptDiv0_baseAlt_P4_move (m : ℤ_[7]) (hm : m ≠ 0) :
    let p := diskParam .P4 m
    Disjoint (ptDiv0Q7 .P4 m).1.support (baseAltQ7 .P4).1.support ∧
    h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P4) =
      log7 (((p.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7])) -
      h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P1) -
      h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P3) -
      h7LocQ7 (ptDiv0Q7 .P4 m) (baseAltQ7 .P5) -
      h7LocQ7 (ptDiv0Q7 .P4 m) baseOffsetQ7 := by
  classical
  rcases h7LocQ7_ptDiv0_XmZ_div_L1 .P4 m hm (Or.inr rfl) with ⟨hdu, hvu⟩
  have hXmZ_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 1 0 0
    rw [h0, Stage2.evalV_zero] at h
    have h1 : Stage2.evalV 1 certLineXmZ_V1 1 0 0 = 1 := by
      unfold certLineXmZ_V1; rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; ring
    rw [h1, map_one] at h; exact one_ne_zero h
  let u := Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1) hXmZ_ne /
           Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne
  have heq : baseAltQ7 .P4 = Stage2.divFunc u - baseAltQ7 .P1 - baseAltQ7 .P3 - baseAltQ7 .P5 - baseOffsetQ7 := by
    apply Subtype.ext
    have hdiv_u : (Stage2.divFunc u).1 = Stage2.divHom 1 _ hXmZ_ne - Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne :=
      Stage2.divHomRatio_val 1 _ _ hXmZ_ne L1_V1_Q7_ne
    have hdivL1 : Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne = D0_altQ7 + RLineF ℚ_[7] 0 := by unfold D0_altQ7; abel
    change Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 - D0_altQ7 =
      (Stage2.divFunc u).1 - (Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 - D0_altQ7) -
      (Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 - D0_altQ7) -
      (Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 - D0_altQ7) - ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0)
    rw [hdiv_u, divHom_XmZ_Q7_occ hXmZ_ne, hdivL1]
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  have d1 := disjoint_ptDiv0Q7_baseAltQ7 .P4 .P1 (by decide) (by decide) m
  have d3 := disjoint_ptDiv0Q7_baseAltQ7 .P4 .P3 (by decide) (by decide) m
  have d5 := disjoint_ptDiv0Q7_baseAltQ7 .P4 .P5 (by decide) (by decide) m
  have dO := disjoint_ptDiv0Q7_baseOffsetQ7 .P4 m
  have da := disjoint_support_sub hdu.symm d1
  have db := disjoint_support_sub da d3
  have dc := disjoint_support_sub db d5
  refine ⟨heq.symm ▸ disjoint_support_sub dc dO, ?_⟩
  rw [heq, h7LocQ7_sub_right dc dO, h7LocQ7_sub_right db d5, h7LocQ7_sub_right da d3, h7LocQ7_sub_right hdu.symm d1, hvu]

/-- Exact `2 • baseAltQ7 .P2` move via `(X - Y - Z) / L1`: eliminates `2*P2` self-collision on `P2`! -/
lemma h7LocQ7_ptDiv0_two_baseAlt_P2_move (m : ℤ_[7]) (hm : m ≠ 0) :
    let p := diskParam .P2 m
    Disjoint (ptDiv0Q7 .P2 m).1.support ((2 : ℤ) • baseAltQ7 .P2).1.support ∧
    h7LocQ7 (ptDiv0Q7 .P2 m) ((2 : ℤ) • baseAltQ7 .P2) =
      log7 (((p.1 - p.2.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7])) -
      h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P3) -
      h7LocQ7 (ptDiv0Q7 .P2 m) (baseAltQ7 .P6) -
      h7LocQ7 (ptDiv0Q7 .P2 m) baseOffsetQ7 := by
  classical
  intro p
  have hX_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 1 0 0
    rw [h0, Stage2.evalV_zero] at h
    have h1 : Stage2.evalV 1 certLineXmYmZ_V1 1 0 0 = 1 := by
      unfold certLineXmYmZ_V1; rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; ring
    rw [h1, map_one] at h; exact one_ne_zero h
  let u := Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1) hX_ne /
           Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne
  have hX_Q : Stage2.evalV 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1) (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) =
      ((p.1 - p.2.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    have h1 : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 = Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1) := by
      unfold certLineXmYmZ_V1; rw [mapV_linFormV1]; simp
    rw [h1, Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskParam_coe_qfPoly .P2 m)]; simp [p]; ring
  have hL1_Q : Stage2.evalV 1 (L1_V1_b ℚ_[7]) (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) =
      ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    unfold L1_V1_b; rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskParam_coe_qfPoly .P2 m)]; simp [p]
  have hX_Q_ne : ((p.1 - p.2.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => by
    have hpl : Stage2.ptPlace (diskParamPt .P2 m) ∈ (Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1) hX_ne).support := by
      rw [Finsupp.mem_support_iff]; apply ne_of_gt
      unfold diskParamPt; rw [Stage2.divHom_ptPlace_pos_iff]; exact hX_Q.trans h0
    rw [divHom_XmYmZ_Q7_occ hX_ne] at hpl
    have hmem : Stage2.ptPlace (diskParamPt .P2 m) = Stage2.ptPlace (diskParamPt .P2 0) ∨
        Stage2.ptPlace (diskParamPt .P2 m) = Stage2.ptPlace (diskParamPt .P3 0) ∨
        Stage2.ptPlace (diskParamPt .P2 m) = Stage2.ptPlace (diskParamPt .P6 0) := by
      rcases Finset.mem_union.mp (Finsupp.support_add hpl) with h23 | h6
      · rcases Finset.mem_union.mp (Finsupp.support_add h23) with h2 | h3
        · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset (support_zsmul_subset (2 : ℤ) _ h2)))
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h3)))
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h6)))
    rcases hmem with h | h | h
    · exact hm (ptPlace_diskParamPt_inj h).2
    · exact (by decide : Disk11.P2 ≠ .P3) (ptPlace_diskParamPt_inj h).1
    · exact (by decide : Disk11.P2 ≠ .P6) (ptPlace_diskParamPt_inj h).1
  have hL1_Q_ne : ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := by simpa [p] using diskParam_L1_Q7_ne_occ .P2 m
  have hordQ : Stage2.ordAt (Stage2.ptPlace (diskParamPt .P2 m)) u = 0 := by
    have h1 := congrFun (congrArg DFunLike.coe (Stage2.divHomRatio_val 1 _ _ hX_ne L1_V1_Q7_ne)) (Stage2.ptPlace (diskParamPt .P2 m))
    change Stage2.ordAt _ u = _ at h1; rw [h1, Finsupp.sub_apply]
    have ha : Stage2.divHom 1 _ hX_ne (Stage2.ptPlace (diskParamPt .P2 m)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 1 _ hX_ne _ _ _ (diskParam_coe_ne .P2 m) (diskParam_coe_qfPoly .P2 m)).not.mpr
        (hX_Q.symm ▸ hX_Q_ne))) (Stage2.divHom_nonneg 1 _ _ _)
    have hb : Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne (Stage2.ptPlace (diskParamPt .P2 m)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 1 _ L1_V1_Q7_ne _ _ _ (diskParam_coe_ne .P2 m) (diskParam_coe_qfPoly .P2 m)).not.mpr
        (hL1_Q.symm ▸ hL1_Q_ne))) (Stage2.divHom_nonneg 1 _ _ _)
    rw [ha, hb, sub_self]
  have hQ0 : qfPoly (1 : ℚ_[7]) 0 0 = 0 := by unfold qfPoly; ring
  have hne0 : (1 : ℚ_[7]) ≠ 0 ∨ (0 : ℚ_[7]) ≠ 0 ∨ (0 : ℚ_[7]) ≠ 0 := Or.inl one_ne_zero
  have hP0_eq : Stage2.Place.inf .P0 = Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0) := by rw [← Stage2.ptPlace_P0]; rfl
  have hX_0 : Stage2.evalV 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1) (1 : ℚ_[7]) 0 0 = 1 := by
    have h1 : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 = Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1) := by
      unfold certLineXmYmZ_V1; rw [mapV_linFormV1]; simp
    rw [h1, Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ0]; ring
  have hL1_0 : Stage2.evalV 1 (L1_V1_b ℚ_[7]) (1 : ℚ_[7]) 0 0 = 1 := by
    unfold L1_V1_b; rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ0]; ring
  have hord0 : Stage2.ordAt (Stage2.Place.inf .P0) u = 0 := by
    rw [hP0_eq]
    have h1 := congrFun (congrArg DFunLike.coe (Stage2.divHomRatio_val 1 _ _ hX_ne L1_V1_Q7_ne)) (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0))
    change Stage2.ordAt _ u = _ at h1; rw [h1, Finsupp.sub_apply]
    have ha : Stage2.divHom 1 _ hX_ne (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 1 _ hX_ne 1 0 0 hne0 hQ0).not.mpr (hX_0.symm ▸ one_ne_zero))) (Stage2.divHom_nonneg 1 _ _ _)
    have hb : Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 1 _ L1_V1_Q7_ne 1 0 0 hne0 hQ0).not.mpr (hL1_0.symm ▸ one_ne_zero))) (Stage2.divHom_nonneg 1 _ _ _)
    rw [ha, hb, sub_self]
  have hnrQ : Stage2.normRes (Stage2.ptPlace (diskParamPt .P2 m)) u.val =
      ((p.1 - p.2.1 - p.2.2 : ℤ_[7]) : ℚ_[7]) / ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) := by
    change Stage2.normRes _ (Stage2.toFuncField 1 _ / Stage2.toFuncField 1 _) = _
    unfold diskParamPt; rw [Stage2.normRes_ptPlace_divHomRatio _ _ (diskParam_coe_ne .P2 m) (diskParam_coe_qfPoly .P2 m) (hL1_Q.symm ▸ hL1_Q_ne), hX_Q, hL1_Q]
  have hnr0 : Stage2.normRes (Stage2.Place.inf .P0) u.val = 1 := by
    rw [hP0_eq]; change Stage2.normRes _ (Stage2.toFuncField 1 _ / Stage2.toFuncField 1 _) = _
    rw [Stage2.normRes_ptPlace_divHomRatio _ _ hne0 hQ0 (hL1_0.symm ▸ one_ne_zero), hX_0, hL1_0, div_one]
  rcases h7LocQ7_ptDiv0_divFunc_of_normRes .P2 m u hordQ hord0 with ⟨hdu, hvu⟩
  rw [hnrQ, hnr0, div_one] at hvu
  have heq : (2 : ℤ) • baseAltQ7 .P2 = Stage2.divFunc u - baseAltQ7 .P3 - baseAltQ7 .P6 - baseOffsetQ7 := by
    apply Subtype.ext
    have hdiv_u : (Stage2.divFunc u).1 = Stage2.divHom 1 _ hX_ne - Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne :=
      Stage2.divHomRatio_val 1 _ _ hX_ne L1_V1_Q7_ne
    have hdivL1 : Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne = D0_altQ7 + RLineF ℚ_[7] 0 := by unfold D0_altQ7; abel
    change (2 : ℤ) • (Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 - D0_altQ7) =
      (Stage2.divFunc u).1 - (Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 - D0_altQ7) -
      (Finsupp.single (Stage2.ptPlace (diskParamPt .P6 0)) 1 - D0_altQ7) - ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0)
    rw [hdiv_u, divHom_XmYmZ_Q7_occ hX_ne, hdivL1]
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  have d3 := disjoint_ptDiv0Q7_baseAltQ7 .P2 .P3 (by decide) (by decide) m
  have d6 := disjoint_ptDiv0Q7_baseAltQ7 .P2 .P6 (by decide) (by decide) m
  have dO := disjoint_ptDiv0Q7_baseOffsetQ7 .P2 m
  have da := disjoint_support_sub hdu.symm d3
  have db := disjoint_support_sub da d6
  refine ⟨heq.symm ▸ disjoint_support_sub db dO, ?_⟩
  rw [heq, h7LocQ7_sub_right db dO, h7LocQ7_sub_right da d6, h7LocQ7_sub_right hdu.symm d3, hvu]

/-! ## Section 4: `ModSerN` Lifting of `chowMovingF`, Exact `fA(0)` Rational Identification, & `ptDiv0` Splits -/

/-- Lift `chowMovingF` to `ModSerN M` (`M ≥ 5`, used for `T3 P0` with `M = 6`). -/
lemma toModSerN_chowMovingF {d M : ℕ} (hM : 0 < M) (lam : ℤ)
    (Pw vA : Fin d → PowerSeries ℤ_[7]) (e0Z : Stage2.V 3 ℤ) (bZ : Fin d → Stage2.V 3 ℤ)
    (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat lam Pw vA
      (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s))).det) ≠ 0)
    (pwN vaN : Fin d → ModSerN M) (hPwN : ∀ i, toModSerN M (Pw i) = pwN i) (hVAN : ∀ i, toModSerN M (vA i) = vaN i)
    (MN : Matrix (Fin d) (Fin d) (ModSerN M)) (rhsN betaN : Fin d → ModSerN M) (fAN : Stage2.V 3 (ModSerN M))
    (hMN :
      let xQN : Fin d → ModSerN M := quotOne - quotW + ((lam - 1 : ℤ) : ModSerN M) • vaN
      let yQN : Fin d → ModSerN M := quotW - ((lam : ℤ) : ModSerN M) • vaN
      ∀ i j, evalV3_quot pwN (Stage2.mapV 3 (Int.castRingHom (ModSerN M)) (bZ j)) xQN yQN vaN i = MN i j)
    (hrhsN :
      let xQN : Fin d → ModSerN M := quotOne - quotW + ((lam - 1 : ℤ) : ModSerN M) • vaN
      let yQN : Fin d → ModSerN M := quotW - ((lam : ℤ) : ModSerN M) • vaN
      ∀ i, -evalV3_quot pwN (Stage2.mapV 3 (Int.castRingHom (ModSerN M)) e0Z) xQN yQN vaN i = rhsN i)
    (hdet7 : mod5To7 (MN.det.coeff ⟨0, hM⟩) ≠ 0) (hsol : MN *ᵥ betaN = rhsN)
    (hfAN : ∀ e, (e0Z e : ModSerN M) + ∑ s : Fin d, betaN s * (bZ s e : ModSerN M) = fAN e) :
    ∀ e, toModSerN M (chowMovingF lam Pw vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)
      (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) hM_det e) = fAN e := by
  let xQ := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
  let yQ := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
  let xQN : Fin d → ModSerN M := quotOne - quotW + ((lam - 1 : ℤ) : ModSerN M) • vaN
  let yQN : Fin d → ModSerN M := quotW - ((lam : ℤ) : ModSerN M) • vaN
  have hPw_eq : toModSerN M ∘ Pw = pwN := funext hPwN
  have hVA_eq : toModSerN M ∘ vA = vaN := funext hVAN
  have hxQ_eq : toModSerN M ∘ xQ = xQN := by
    funext i
    change toModSerN M ((quotOne : Fin d → PowerSeries ℤ_[7]) i - (quotW : Fin d → PowerSeries ℤ_[7]) i +
      PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) * vA i) =
      (quotOne : Fin d → ModSerN M) i - (quotW : Fin d → ModSerN M) i + ((lam - 1 : ℤ) : ModSerN M) * vaN i
    simp only [map_add, map_sub, map_mul, toModSerN_C_int, hVAN i, quotOne, quotConst, quotW]
    split_ifs <;> simp
  have hyQ_eq : toModSerN M ∘ yQ = yQN := by
    funext i
    change toModSerN M ((quotW : Fin d → PowerSeries ℤ_[7]) i - PowerSeries.C (lam : ℤ_[7]) * vA i) =
      (quotW : Fin d → ModSerN M) i - (lam : ModSerN M) * vaN i
    simp only [map_sub, map_mul, toModSerN_C_int, hVAN i, quotW]
    split_ifs <;> simp
  have hC : ∀ (v : Stage2.V 3 ℤ), Stage2.mapV 3 (toModSerN M) (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) v)) =
      Stage2.mapV 3 (Int.castRingHom (ModSerN M)) v := fun v => by
    funext e; simp only [Stage2.mapV, eq_intCast]; exact toModSerN_C_int M (v e)
  have hA_eq : ∀ i j, toModSerN M (chowEvalMat lam Pw vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) i j) = MN i j := fun i j => by
    have h1 := congrFun (map_evalV3_quot (toModSerN M) Pw (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ j))) xQ yQ vA) i
    rw [hPw_eq, hxQ_eq, hyQ_eq, hVA_eq, hC] at h1; exact h1.trans (hMN i j)
  let rhs : Fin d → PowerSeries ℤ_[7] := fun i =>
    -evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)) xQ yQ vA i
  have hb_eq : ∀ i, toModSerN M (rhs i) = rhsN i := fun i => by
    change toModSerN M (-evalV3_quot Pw _ xQ yQ vA i) = rhsN i; rw [map_neg]
    have h1 := congrFun (map_evalV3_quot (toModSerN M) Pw (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)) xQ yQ vA) i
    rw [hPw_eq, hxQ_eq, hyQ_eq, hVA_eq, hC] at h1; exact (congrArg Neg.neg h1).trans (hrhsN i)
  rcases toModSerN_solveMatPS_of_mulVec hM _ rhs MN rhsN betaN hA_eq hb_eq hdet7 hsol with ⟨_, hbeta⟩
  intro e; rw [← hfAN e]
  change toModSerN M ((Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z) +
    ∑ s : Fin d, solveMatPS _ hM_det rhs s • Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s))) e) = _
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul,
    Stage2.mapV, eq_intCast, toModSerN_C_int, hbeta]

/-- Identify `vA(0) = vA0_Q` over `ℚ` for `r ≥ 0` from `toTruncSerQ7Hom (r + 1)` on `Pw, Qv`! -/
lemma chowVA_const_eq_rat {d r : ℕ} (Pw Qv : Fin d → PowerSeries ℤ_[7])
    (hD_lt : ∀ k < r, PowerSeries.coeff k (quotMulMat Pw (quotDeriv Pw)).det = 0)
    (hD_unit : PadicInt.toZMod (PowerSeries.coeff r (quotMulMat Pw (quotDeriv Pw)).det) ≠ 0)
    (hR_lt : ∀ i, ∀ k < r, PowerSeries.coeff k (quotAdj Pw (quotDeriv Pw) Qv i) = 0)
    (pwQ qvQ : Fin d → TruncSerQ (r + 1))
    (hPwQ : ∀ i, toTruncSerQ7Hom (r + 1) (Pw i) = truncSerQToQ7 (r + 1) (pwQ i))
    (hQvQ : ∀ i, toTruncSerQ7Hom (r + 1) (Qv i) = truncSerQToQ7 (r + 1) (qvQ i))
    (vA0 : Fin d → ℚ)
    (hvA0 : ∀ i, (quotMulMat pwQ (quotDeriv pwQ)).det.coeff ⟨r, Nat.lt_succ_self r⟩ * vA0 i =
      (quotAdj pwQ (quotDeriv pwQ) qvQ i).coeff ⟨r, Nat.lt_succ_self r⟩) :
    ∀ i, ((PowerSeries.constantCoeff (chowVA r Pw Qv hD_lt hD_unit hR_lt i) : ℤ_[7]) : ℚ_[7]) = (vA0 i : ℚ_[7]) := by
  have hder_map : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (p : Fin d → R),
      φ ∘ quotDeriv p = quotDeriv (φ ∘ p) := fun φ p => by
    funext i; simp only [Function.comp, quotDeriv]; split_ifs <;> simp
  have hdet_map : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (p : Fin d → R),
      φ (quotMulMat p (quotDeriv p)).det = (quotMulMat (φ ∘ p) (quotDeriv (φ ∘ p))).det := fun φ p => by
    rw [RingHom.map_det φ (quotMulMat p (quotDeriv p))]
    have hm := map_quotMulMat φ p (quotDeriv p); rw [hder_map φ p] at hm; exact congrArg Matrix.det hm
  have hadj_map : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (p q : Fin d → R) (i : Fin d),
      φ (quotAdj p (quotDeriv p) q i) = quotAdj (φ ∘ p) (quotDeriv (φ ∘ p)) (φ ∘ q) i := fun φ p q i => by
    unfold quotAdj; have hm := map_quotMulMat φ p (quotDeriv p); rw [hder_map φ p] at hm
    change φ ((quotMulMat p (quotDeriv p)).adjugate.mulVec q i) = _
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := congrFun (congrFun (RingHom.map_adjugate φ (quotMulMat p (quotDeriv p))) i) j
    have ha' : φ ((quotMulMat p (quotDeriv p)).adjugate i j) = (quotMulMat (φ ∘ p) (quotDeriv (φ ∘ p))).adjugate i j := by
      simpa [RingHom.mapMatrix_apply, Matrix.map_apply, hm] using ha
    rw [ha']; rfl
  have hDr : ((PowerSeries.coeff r (quotMulMat Pw (quotDeriv Pw)).det : ℤ_[7]) : ℚ_[7]) =
      ((quotMulMat pwQ (quotDeriv pwQ)).det.coeff ⟨r, Nat.lt_succ_self r⟩ : ℚ_[7]) := by
    have h1 : toTruncSerQ7Hom (r + 1) (quotMulMat Pw (quotDeriv Pw)).det =
        truncSerQToQ7 (r + 1) (quotMulMat pwQ (quotDeriv pwQ)).det := by
      rw [hdet_map (toTruncSerQ7Hom (r + 1)) Pw, show toTruncSerQ7Hom (r + 1) ∘ Pw = truncSerQToQ7 (r + 1) ∘ pwQ from funext hPwQ,
        ← hdet_map (truncSerQToQ7 (r + 1)) pwQ]
    exact congrArg (fun s : TruncSerQ7 (r + 1) => s.coeff ⟨r, Nat.lt_succ_self r⟩) h1
  have hRr : ∀ i, ((PowerSeries.coeff r (quotAdj Pw (quotDeriv Pw) Qv i) : ℤ_[7]) : ℚ_[7]) =
      ((quotAdj pwQ (quotDeriv pwQ) qvQ i).coeff ⟨r, Nat.lt_succ_self r⟩ : ℚ_[7]) := fun i => by
    have h1 : toTruncSerQ7Hom (r + 1) (quotAdj Pw (quotDeriv Pw) Qv i) =
        truncSerQToQ7 (r + 1) (quotAdj pwQ (quotDeriv pwQ) qvQ i) := by
      rw [hadj_map (toTruncSerQ7Hom (r + 1)) Pw Qv i,
        show toTruncSerQ7Hom (r + 1) ∘ Pw = truncSerQToQ7 (r + 1) ∘ pwQ from funext hPwQ,
        show toTruncSerQ7Hom (r + 1) ∘ Qv = truncSerQToQ7 (r + 1) ∘ qvQ from funext hQvQ,
        ← hadj_map (truncSerQToQ7 (r + 1)) pwQ qvQ i]
    exact congrArg (fun s : TruncSerQ7 (r + 1) => s.coeff ⟨r, Nat.lt_succ_self r⟩) h1
  have hDr_ne : ((PowerSeries.coeff r (quotMulMat Pw (quotDeriv Pw)).det : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 =>
    hD_unit (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  intro i
  have hmul : PowerSeries.constantCoeff (divXPowPS r (quotMulMat Pw (quotDeriv Pw)).det hD_lt) *
      PowerSeries.constantCoeff (chowVA r Pw Qv hD_lt hD_unit hR_lt i) =
      PowerSeries.constantCoeff (divXPowPS r (quotAdj Pw (quotDeriv Pw) Qv i) (hR_lt i)) := by
    rw [← map_mul]; unfold chowVA
    rw [← mul_assoc, mul_comm (divXPowPS r _ hD_lt), invUnitPS_mul, one_mul]
  have hmulQ := congrArg (algebraMap ℤ_[7] ℚ_[7]) hmul
  rw [map_mul] at hmulQ
  have hc1 : PowerSeries.constantCoeff (divXPowPS r (quotMulMat Pw (quotDeriv Pw)).det hD_lt) =
      PowerSeries.coeff r (quotMulMat Pw (quotDeriv Pw)).det := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]
  have hc2 : PowerSeries.constantCoeff (divXPowPS r (quotAdj Pw (quotDeriv Pw) Qv i) (hR_lt i)) =
      PowerSeries.coeff r (quotAdj Pw (quotDeriv Pw) Qv i) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]
  rw [hc1, hc2] at hmulQ
  have hmulQ' : ((PowerSeries.coeff r (quotMulMat Pw (quotDeriv Pw)).det : ℤ_[7]) : ℚ_[7]) *
      ((PowerSeries.constantCoeff (chowVA r Pw Qv hD_lt hD_unit hR_lt i) : ℤ_[7]) : ℚ_[7]) =
      ((PowerSeries.coeff r (quotAdj Pw (quotDeriv Pw) Qv i) : ℤ_[7]) : ℚ_[7]) := hmulQ
  apply mul_left_cancel₀ hDr_ne
  rw [hmulQ', hDr, hRr i, ← Rat.cast_mul, hvA0 i]

/-- Identify `fA(0) = mapV 3 (Rat.castHom ℚ_[7]) fA0_Q` from exact rational `pw0, vA0, beta0`! -/
lemma chowMovingF_const_eq_rat {d : ℕ} (lam : ℤ)
    (Pw vA : Fin d → PowerSeries ℤ_[7]) (e0Z : Stage2.V 3 ℤ) (bZ : Fin d → Stage2.V 3 ℤ)
    (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat lam Pw vA
      (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s))).det) ≠ 0)
    (pw0 vA0 beta0 : Fin d → ℚ) (fA0Q : Stage2.V 3 ℚ)
    (hpw0 : ∀ i, ((PowerSeries.constantCoeff (Pw i) : ℤ_[7]) : ℚ_[7]) = (pw0 i : ℚ_[7]))
    (hvA0 : ∀ i, ((PowerSeries.constantCoeff (vA i) : ℤ_[7]) : ℚ_[7]) = (vA0 i : ℚ_[7]))
    (hsolQ :
      let xQ : Fin d → ℚ := quotOne - quotW + ((lam - 1 : ℤ) : ℚ) • vA0
      let yQ : Fin d → ℚ := quotW - (lam : ℚ) • vA0
      let MQ : Matrix (Fin d) (Fin d) ℚ := fun i j => evalV3_quot pw0 (Stage2.mapV 3 (Int.castRingHom ℚ) (bZ j)) xQ yQ vA0 i
      let rhsQ : Fin d → ℚ := fun i => -evalV3_quot pw0 (Stage2.mapV 3 (Int.castRingHom ℚ) e0Z) xQ yQ vA0 i
      MQ *ᵥ beta0 = rhsQ)
    (hfA0 : ∀ e, (e0Z e : ℚ) + ∑ s : Fin d, beta0 s * (bZ s e : ℚ) = fA0Q e) :
    Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff
      (chowMovingF lam Pw vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)
        (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) hM_det)) =
      Stage2.mapV 3 (Rat.castHom ℚ_[7]) fA0Q := by
  let φ : PowerSeries ℤ_[7] →+* ℚ_[7] := (algebraMap ℤ_[7] ℚ_[7]).comp PowerSeries.constantCoeff
  let xQ := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
  let yQ := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
  let xQ0 : Fin d → ℚ := quotOne - quotW + ((lam - 1 : ℤ) : ℚ) • vA0
  let yQ0 : Fin d → ℚ := quotW - (lam : ℚ) • vA0
  have hPw_eq : φ ∘ Pw = (Rat.castHom ℚ_[7]) ∘ pw0 := funext hpw0
  have hvA_eq : φ ∘ vA = (Rat.castHom ℚ_[7]) ∘ vA0 := funext hvA0
  have hxQ_eq : φ ∘ xQ = (Rat.castHom ℚ_[7]) ∘ xQ0 := by
    funext i
    change φ ((quotOne : Fin d → PowerSeries ℤ_[7]) i - (quotW : Fin d → PowerSeries ℤ_[7]) i +
      PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) * vA i) =
      (((quotOne : Fin d → ℚ) i - (quotW : Fin d → ℚ) i + ((lam - 1 : ℤ) : ℚ) * vA0 i : ℚ) : ℚ_[7])
    have hL : φ (PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7])) = ((lam - 1 : ℤ) : ℚ_[7]) := by simp [φ]
    have hv : φ (vA i) = (vA0 i : ℚ_[7]) := hvA0 i
    simp only [map_add, map_sub, map_mul, hL, hv, quotOne, quotConst, quotW]
    split_ifs <;> simp
  have hyQ_eq : φ ∘ yQ = (Rat.castHom ℚ_[7]) ∘ yQ0 := by
    funext i
    change φ ((quotW : Fin d → PowerSeries ℤ_[7]) i - PowerSeries.C (lam : ℤ_[7]) * vA i) =
      (((quotW : Fin d → ℚ) i - (lam : ℚ) * vA0 i : ℚ) : ℚ_[7])
    have hL : φ (PowerSeries.C (lam : ℤ_[7])) = (lam : ℚ_[7]) := by simp [φ]
    have hv : φ (vA i) = (vA0 i : ℚ_[7]) := hvA0 i
    simp only [map_sub, map_mul, hL, hv, quotW]
    split_ifs <;> simp
  have hC : ∀ (v : Stage2.V 3 ℤ), Stage2.mapV 3 φ (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) v)) =
      Stage2.mapV 3 (Rat.castHom ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) v) := fun v => by
    funext e; simp [Stage2.mapV, φ]
  let MQ : Matrix (Fin d) (Fin d) ℚ := fun i j => evalV3_quot pw0 (Stage2.mapV 3 (Int.castRingHom ℚ) (bZ j)) xQ0 yQ0 vA0 i
  let rhsQ : Fin d → ℚ := fun i => -evalV3_quot pw0 (Stage2.mapV 3 (Int.castRingHom ℚ) e0Z) xQ0 yQ0 vA0 i
  have hM_map : ∀ i j, φ (chowEvalMat lam Pw vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) i j) = (MQ i j : ℚ_[7]) := fun i j => by
    have h1 := congrFun (map_evalV3_quot φ Pw (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ j))) xQ yQ vA) i
    rw [hPw_eq, hxQ_eq, hyQ_eq, hvA_eq, hC, ← map_evalV3_quot (Rat.castHom ℚ_[7])] at h1; exact h1
  let rhs : Fin d → PowerSeries ℤ_[7] := fun i =>
    -evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)) xQ yQ vA i
  have hrhs_map : ∀ i, φ (rhs i) = (rhsQ i : ℚ_[7]) := fun i => by
    change φ (-evalV3_quot Pw _ xQ yQ vA i) = _; rw [map_neg]
    have h1 := congrFun (map_evalV3_quot φ Pw (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)) xQ yQ vA) i
    rw [hPw_eq, hxQ_eq, hyQ_eq, hvA_eq, hC, ← map_evalV3_quot (Rat.castHom ℚ_[7])] at h1
    exact (congrArg Neg.neg h1).trans (map_neg (Rat.castHom ℚ_[7]) _).symm
  let M7 := MQ.map (Rat.castHom ℚ_[7])
  have hdet_ne : M7.det ≠ 0 := by
    have hdet_eq : M7.det = φ (chowEvalMat lam Pw vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s))).det := by
      rw [RingHom.map_det φ]; congr 1; apply Matrix.ext; intro i j; exact (hM_map i j).symm
    rw [hdet_eq]; exact fun h0 => hM_det (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
  have hbeta_eq : ∀ s, φ (solveMatPS _ hM_det rhs s) = (beta0 s : ℚ_[7]) := by
    have hm1 : M7 *ᵥ (fun s => φ (solveMatPS _ hM_det rhs s)) = fun i => (rhsQ i : ℚ_[7]) := by
      funext i
      have h := congrArg φ (congrFun (mulVec_solveMatPS _ hM_det rhs) i)
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hM_map, hrhs_map] at h ⊢; exact h
    have hm2 : M7 *ᵥ (fun s => (beta0 s : ℚ_[7])) = fun i => (rhsQ i : ℚ_[7]) := by
      funext i
      have h := congrArg (Rat.castHom ℚ_[7]) (congrFun hsolQ i)
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul] at h ⊢; exact h
    have hdiff : M7 *ᵥ ((fun s => φ (solveMatPS _ hM_det rhs s)) - (fun s => (beta0 s : ℚ_[7]))) = 0 := by
      rw [Matrix.mulVec_sub, hm1, hm2, sub_self]
    have hadj := congrArg M7.adjugate.mulVec hdiff
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
    intro s; have hs := congrFun hadj s; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hdet_ne)
  funext e
  change φ ((Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z) +
    ∑ s : Fin d, solveMatPS _ hM_det rhs s • Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s))) e) = (fA0Q e : ℚ_[7])
  rw [← hfA0 e]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul,
    Stage2.mapV, eq_intCast, hbeta_eq]
  change ((e0Z e : ℤ) : ℚ_[7]) + ∑ s : Fin d, (beta0 s : ℚ_[7]) * ((bZ s e : ℤ) : ℚ_[7]) = _
  simp

/-- Split `h7LocQ7 (ptDiv0Q7 Q m) D = h7LocQ7 (baseDiv0Q7 Q) D + h7LocQ7 (tiny Q m 0) D`. -/
lemma h7LocQ7_ptDiv0_split_base_tiny (Q : Disk11) (m : ℤ_[7]) (D : Stage2.Div0 ℚ_[7])
    (h1 : Disjoint (baseDiv0Q7 Q).1.support D.1.support)
    (h2 : Disjoint (tinyDiv [(Q, m, 0)]).support D.1.support) :
    h7LocQ7 (ptDiv0Q7 Q m) D =
      h7LocQ7 (baseDiv0Q7 Q) D + h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ D := by
  rw [ptDiv0Q7_eq_base_add_tiny, h7LocQ7_add_left h1 h2]

private lemma mem_support_tiny1_iff (B : Disk11) (a b : ℤ_[7]) {v : Stage2.Place ℚ_[7]}
    (hv : v ∈ (tinyDiv [(B, a, b)]).support) :
    v = Stage2.ptPlace (diskParamPt B a) ∨ v = Stage2.ptPlace (diskParamPt B b) := by
  classical
  simp only [tinyDiv, add_zero] at hv
  rcases Finset.mem_union.mp (Finsupp.support_sub hv) with x | y
  · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset x))
  · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset y))

private lemma mem_support_ptDiv0_iff (Q : Disk11) (m : ℤ_[7]) {v : Stage2.Place ℚ_[7]}
    (hv : v ∈ (ptDiv0Q7 Q m).1.support) :
    v = Stage2.ptPlace (diskParamPt Q m) ∨ v = Stage2.ptPlace (diskParamPt .P0 0) := by
  classical
  rcases Finset.mem_union.mp (Finsupp.support_sub hv) with x | y
  · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset x))
  · rw [← ptPlace_diskParamPt_inf .P0] at y
    exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset y))

private lemma disjoint_ptDiv0_tiny1_occ (Q B : Disk11) (hBQ : B ≠ Q) (hB0 : B ≠ .P0) (m a b : ℤ_[7]) :
    Disjoint (ptDiv0Q7 Q m).1.support (tinyDiv [(B, a, b)]).support :=
  Finset.disjoint_left.mpr fun _ hv1 hv2 => by
    rcases mem_support_ptDiv0_iff Q m hv1 with rfl | rfl <;>
      rcases mem_support_tiny1_iff B a b hv2 with he | he <;>
      first | exact hBQ (ptPlace_diskParamPt_inj he).1.symm | exact hB0 (ptPlace_diskParamPt_inj he).1.symm

private lemma disjoint_tiny1_tiny1_occ (Q B : Disk11) (hBQ : B ≠ Q) (m a b : ℤ_[7]) :
    Disjoint (tinyDiv [(Q, m, 0)]).support (tinyDiv [(B, a, b)]).support :=
  Finset.disjoint_left.mpr fun _ hv1 hv2 => by
    rcases mem_support_tiny1_iff Q m 0 hv1 with rfl | rfl <;>
      rcases mem_support_tiny1_iff B a b hv2 with he | he <;>
      exact hBQ (ptPlace_diskParamPt_inj he).1.symm

/-- Split `h7LocQ7 (ptDiv0Q7 Q m) (tiny B mB 0)` into shifted `mB - m0`, constant `baseDiv0Q7 Q`, and tiny-const `Q, B`. -/
lemma h7LocQ7_ptDiv0_tiny_split_m0 (Q B : Disk11) (hBQ : B ≠ Q) (hB0 : B ≠ .P0) (m mB m0 : ℤ_[7]) :
    h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B, mB, 0)], degDiv_tinyDiv _⟩ =
      h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B, mB, m0)], degDiv_tinyDiv _⟩ +
      h7LocQ7 (baseDiv0Q7 Q) ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ := by
  let D0 : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(B, mB, 0)], degDiv_tinyDiv _⟩
  let D1 : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(B, mB, m0)], degDiv_tinyDiv _⟩
  let D2 : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩
  have hsplit : D0 = D1 + D2 := Subtype.ext (by
    change tinyDiv [(B, mB, 0)] = tinyDiv [(B, mB, m0)] + tinyDiv [(B, m0, 0)]
    simp only [tinyDiv, add_zero]; abel)
  have hd1 : Disjoint (ptDiv0Q7 Q m).1.support D1.1.support := disjoint_ptDiv0_tiny1_occ Q B hBQ hB0 m mB m0
  have hd2 : Disjoint (ptDiv0Q7 Q m).1.support D2.1.support := disjoint_ptDiv0_tiny1_occ Q B hBQ hB0 m m0 0
  have hdb : Disjoint (baseDiv0Q7 Q).1.support D2.1.support := disjoint_ptDiv0_tiny1_occ Q B hBQ hB0 0 m0 0
  have hdt : Disjoint (tinyDiv [(Q, m, 0)]).support D2.1.support := disjoint_tiny1_tiny1_occ Q B hBQ m m0 0
  change h7LocQ7 (ptDiv0Q7 Q m) D0 = h7LocQ7 (ptDiv0Q7 Q m) D1 + h7LocQ7 (baseDiv0Q7 Q) D2 +
    h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ D2
  rw [hsplit, h7LocQ7_add_right hd1 hd2, h7LocQ7_ptDiv0_split_base_tiny Q m D2 hdb hdt, add_assoc]

/-! ## Section 5: Quadratic-Mod-`343` Fast Verification Helpers (for `P5` and `P6`) -/

lemma h7TinyW343_quad_occ (k : Fin 3) (B : Disk11) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyW343 k B y = a * y + b * y ^ 2 := by
  refine ⟨7 * mod5To343 ((nuWBasis4 k B).coeff 0) +
      ∑ i : Fin 3, mod4To343 (alphaBasis4 k i) * (7 * mod5To343 (diskOmega5 B i).c0),
    196 * mod5To343 ((nuWBasis4 k B).coeff 1) +
      ∑ i : Fin 3, mod4To343 (alphaBasis4 k i) * (196 * mod5To343 (diskOmega5 B i).c1), fun y => ?_⟩
  unfold h7TinyW343; simp only [add_mul, Finset.sum_mul, mul_add, mul_assoc, Finset.sum_add_distrib]; ring

lemma h7TinyBaseAltRat343_quad_occ (Q B : Disk11) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyBaseAltRat343 Q B y = a * y + b * y ^ 2 := by
  have hw := fun k : Fin 3 => h7TinyW343_quad_occ k B
  choose aw bw hwb using hw
  let d := dlogModSerN4_of_N9 (wAltOrd Q B) (wAltOrd_le_four Q B) (ofList9 (wAlt9LNum Q B)) (ofList9 (wAlt9LDen Q B))
  refine ⟨(∑ k : Fin 3, (aRatInt Q k : ZMod (7 ^ 3)) * aw k) + 7 * mod5To343 (d.coeff 0),
    (∑ k : Fin 3, (aRatInt Q k : ZMod (7 ^ 3)) * bw k) + 196 * mod5To343 (d.coeff 1), fun y => ?_⟩
  unfold h7TinyBaseAltRat343; dsimp only [d]
  simp only [hwb, mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul, mul_assoc]; ring

lemma h7TinyBaseOffset343_quad_occ (B : Disk11) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyBaseOffset343 B y = a * y + b * y ^ 2 := by
  have hr := fun Q : Disk11 => h7TinyBaseAltRat343_quad_occ Q B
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

private lemma h7TinyBaseAlt343_vac_quad_occ (Qv B : Disk11)
    (hV : Qv = .V0 ∨ Qv = .V1 ∨ Qv = .V2 ∨ Qv = .V3) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyBaseAlt343 Qv B y = a * y + b * y ^ 2 := by
  have hr := fun r : Fin 7 => h7TinyBaseAltRat343_quad_occ (ratDisk r) B
  choose ar br hrb using hr
  rcases h7TinyBaseOffset343_quad_occ B with ⟨ao, bo, hob⟩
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

lemma h7TinyBaseAlt343_quad_occ (Q B : Disk11) :
    ∃ a b : ZMod (7 ^ 3), ∀ y : ZMod (7 ^ 3), h7TinyBaseAlt343 Q B y = a * y + b * y ^ 2 := by
  cases Q with
  | P0 | P1 | P2 | P3 | P4 | P5 | P6 => exact h7TinyBaseAltRat343_quad_occ _ B
  | V0 => exact h7TinyBaseAlt343_vac_quad_occ .V0 B (Or.inl rfl)
  | V1 => exact h7TinyBaseAlt343_vac_quad_occ .V1 B (Or.inr (Or.inl rfl))
  | V2 => exact h7TinyBaseAlt343_vac_quad_occ .V2 B (Or.inr (Or.inr (Or.inl rfl)))
  | V3 => exact h7TinyBaseAlt343_vac_quad_occ .V3 B (Or.inr (Or.inr (Or.inr rfl)))

lemma eq_quad343_occ {f : ZMod (7 ^ 3) → ZMod (7 ^ 3)} (hq : ∃ a b, ∀ y, f y = a * y + b * y ^ 2)
    (a0 b0 : ZMod (7 ^ 3)) (h1 : f 1 = a0 + b0) (hm1 : f (-1) = -a0 + b0) (y : ZMod (7 ^ 3)) :
    f y = a0 * y + b0 * y ^ 2 := by
  rcases hq with ⟨a, b, hf⟩
  have h1' := hf 1; have hm1' := hf (-1); rw [h1] at h1'; rw [hm1] at hm1'
  have hinv2 : (172 : ZMod (7 ^ 3)) * 2 = 1 := by decide
  have ha : a = a0 := by linear_combination 172 * (hm1' - h1') - (a - a0) * hinv2
  have hb : b = b0 := by linear_combination -172 * (h1' + hm1') - (b - b0) * hinv2
  rw [hf y, ha, hb]

/-! ## Section 6: Exact `m = 0` Divisor Certifiers for `fA(0)` (`r = 0`) and Zero-Residual Forms `A_Q, B_Q` -/

/-- Exact `divHom 3` of `fA(0)` when `r = 0` (`P1, P2, P3`): `divHom 3 fA(0) = R_eff + E_0 + ∑ [B3_j(m0_j)]`. -/
lemma divHom_chowMovingF_at_zero {d : ℕ} (hd2 : 2 ≤ d) (hd9 : d ≤ 9) (lam : ℤ)
    (Pw Qv vA : Fin d → PowerSeries ℤ_[7])
    (hVA0 :
      let ev := evalPS (7 * 0) (dvd_mul_right 7 0)
      (quotMulMat (ev ∘ Pw) (quotDeriv (ev ∘ Pw))).det ≠ 0 ∧
      quotMul (ev ∘ Pw) (quotDeriv (ev ∘ Pw)) (ev ∘ vA) = ev ∘ Qv)
    (rlines : List (Fin 4)) (fix : List (Disk11 × ℤ)) (B3 : Fin 3 → Disk11)
    (hB3_inj : Function.Injective B3)
    (hdeg_sum : (3 : ℤ) * rlines.length + (fix.map Prod.snd).sum + (d : ℤ) = 9)
    (e0Z : Stage2.V 3 ℤ) (bZ : Fin d → Stage2.V 3 ℤ)
    (he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z) ∈
      Stage2.homSpace 3 ((rlines.map (RLineF ℚ_[7])).sum +
        (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum))
    (hb_R : ∀ s : Fin d, Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) ∈
      Stage2.homSpace 3 ((rlines.map (RLineF ℚ_[7])).sum +
        (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum))
    (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat lam Pw vA
      (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s))).det) ≠ 0)
    (m0 : Fin 3 → ℤ_[7])
    (fA5 : Stage2.V 3 ModSer5)
    (hfA_ms5 : ∀ e, toModSer5 (chowMovingF lam Pw vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)
      (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) hM_det e) = fA5 e)
    (hfA_nz7 : ∃ e, mod5To7 (fA5 e).c0 ≠ 0)
    (h0 : ∀ j, evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j))
      (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff
        (chowMovingF lam Pw vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)
          (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) hM_det)) (B3 j)) = 0)
    (h1 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0 j)
      (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff
        (chowMovingF lam Pw vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)
          (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) hM_det)) (B3 j)))) ≠ 0)
    (hR_disj_B : ∀ (j : Fin 3) (m' : ℤ_[7]),
      Stage2.ptPlace (diskParamPt (B3 j) m') ∉ ((rlines.map (RLineF ℚ_[7])).sum +
        (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support)
    (E0 : Stage2.Div ℚ_[7]) (denW : ℚ_[7]) (chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7])
    (hE0 : IsChowWDiv d E0 denW chowW)
    (hchow_poly :
      let φ : ℤ_[7] →+* ℚ_[7] := algebraMap ℤ_[7] ℚ_[7]
      let ev := evalPS (7 * 0) (dvd_mul_right 7 0)
      ∃ chowP : Polynomial (Polynomial ℚ_[7]),
        (∀ t c : ℚ_[7], chowW (-t) 1 c = (chowP.eval (Polynomial.C c)).eval t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ d) * (chowW (-t) 1 (lam : ℚ_[7]) / denW) =
          evalMonic (fun i => φ (ev (Pw i))) t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (d - 1)) *
          ((Polynomial.derivative chowP).eval (Polynomial.C (lam : ℚ_[7]))).eval t / denW =
          evalQuot (fun i => φ (ev (Qv i))) t))
    (hR_disj_E0 : Disjoint ((rlines.map (RLineF ℚ_[7])).sum +
      (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E0.support)
    (hE0_disj_B : ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (B3 j) m') ∉ E0.support) :
    let fA := chowMovingF lam Pw vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)
      (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) hM_det
    let fA0Q := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA)
    ∃ hfA0Q : fA0Q ≠ 0, Stage2.divHom 3 fA0Q hfA0Q =
      (rlines.map (RLineF ℚ_[7])).sum +
      (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum +
      E0 + ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (m0 j))) 1 := by
  let e0 := Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z
  let b : Fin d → Stage2.V 3 ℤ_[7] := fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)
  let fA := chowMovingF lam Pw vA e0 b hM_det
  let R_eff := (rlines.map (RLineF ℚ_[7])).sum +
    (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum
  have hR_deg : Stage2.degDiv R_eff = 9 - (d : ℤ) := by
    have hrl_d : ∀ L : List (Fin 4), Stage2.degDiv (L.map (RLineF ℚ_[7])).sum = 3 * (L.length : ℤ) := fun L => by
      induction L with
      | nil => simp
      | cons a t ih =>
        have h3 : Stage2.degDiv (RLineF ℚ_[7] a) = 3 := by
          simp only [RLineF, map_sub, Stage2.degDiv_divHom, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]; norm_num
        simp only [List.map_cons, List.sum_cons, List.length_cons, map_add, h3, ih, Nat.cast_add, Nat.cast_one]; ring
    have hfx_d : ∀ L : List (Disk11 × ℤ),
        Stage2.degDiv (L.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum =
          (L.map Prod.snd).sum := fun L => by
      induction L with
      | nil => simp
      | cons bk t ih =>
        simp only [List.map_cons, List.sum_cons, map_add, map_zsmul, Stage2.degDiv_single,
          Stage2.placeDeg_ptPlace, zsmul_eq_mul, mul_one, Nat.cast_one, Int.cast_id, ih]
    rw [map_add, hrl_d, hfx_d]; omega
  have hq0_mod7 : Stage2.mapV 3 PadicInt.toZMod (Stage2.mapV 3 PowerSeries.constantCoeff fA) ≠ 0 := by
    intro h0'; rcases hfA_nz7 with ⟨e, he⟩
    have h := congrFun h0' e; simp only [Stage2.mapV, Pi.zero_apply] at h
    rw [toZMod_cc_of_ms5 (hfA_ms5 e)] at h; exact he h
  have hE_le :
      let ev := evalPS (7 * 0) (dvd_mul_right 7 0)
      let φQ := algebraMap ℤ_[7] ℚ_[7]
      let xQ' := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
      let yQ' := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
      ∀ (f : Stage2.V 3 ℤ_[7]) (hfQ : Stage2.mapV 3 φQ f ≠ 0),
        evalV3_quot (ev ∘ Pw) f (ev ∘ xQ') (ev ∘ yQ') (ev ∘ vA) = 0 →
        E0 ≤ Stage2.divHom 3 (Stage2.mapV 3 φQ f) hfQ := by
    intro ev φQ xQ' yQ' f hfQ hf_van
    have hder2 : φQ ∘ quotDeriv (ev ∘ Pw) = quotDeriv (fun i => φQ (ev (Pw i))) := by
      funext i; simp only [Function.comp, quotDeriv]; split_ifs <;> simp
    have hdiscQ : (quotMulMat (fun i => φQ (ev (Pw i))) (quotDeriv (fun i => φQ (ev (Pw i))))).det ≠ 0 := by
      have hm' := map_quotMulMat φQ (ev ∘ Pw) (quotDeriv (ev ∘ Pw)); rw [hder2] at hm'
      have hdetQ : (quotMulMat (fun i => φQ (ev (Pw i))) (quotDeriv (fun i => φQ (ev (Pw i))))).det =
          φQ (quotMulMat (ev ∘ Pw) (quotDeriv (ev ∘ Pw))).det := by
        change (quotMulMat (φQ ∘ ev ∘ Pw) (quotDeriv (fun i => φQ (ev (Pw i))))).det = _
        rw [← hm']; change (φQ.mapMatrix _).det = _; exact (RingHom.map_det φQ _).symm
      rw [hdetQ]; exact fun h0' => hVA0.1 (PadicInt.coe_eq_zero.mp h0')
    have hvAQ : quotMul (fun i => φQ (ev (Pw i))) (quotDeriv (fun i => φQ (ev (Pw i)))) (fun i => φQ (ev (vA i))) =
        (fun i => φQ (ev (Qv i))) := by
      have h1' := map_quotMul φQ (ev ∘ Pw) (quotDeriv (ev ∘ Pw)) (ev ∘ vA); rw [hder2] at h1'
      exact h1'.symm.trans (by funext i; exact congrArg φQ (congrFun hVA0.2 i))
    have hf_vanQ : evalV3_quot (fun i => φQ (ev (Pw i))) (Stage2.mapV 3 φQ f)
        (quotOne - quotW + ((lam - 1 : ℤ) : ℚ_[7]) • (fun i => φQ (ev (vA i))))
        (quotW - (lam : ℚ_[7]) • (fun i => φQ (ev (vA i)))) (fun i => φQ (ev (vA i))) = 0 := by
      have hx : φQ ∘ (ev ∘ xQ') = quotOne - quotW + ((lam - 1 : ℤ) : ℚ_[7]) • (fun i => φQ (ev (vA i))) := by
        funext i; change φQ (ev ((quotOne : Fin d → PowerSeries ℤ_[7]) i - (quotW : Fin d → PowerSeries ℤ_[7]) i +
          PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) * vA i)) = _
        simp only [map_add, map_sub, map_mul, map_intCast, quotOne, quotConst, quotW,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
      have hy : φQ ∘ (ev ∘ yQ') = quotW - (lam : ℚ_[7]) • (fun i => φQ (ev (vA i))) := by
        funext i; change φQ (ev ((quotW : Fin d → PowerSeries ℤ_[7]) i - PowerSeries.C (lam : ℤ_[7]) * vA i)) = _
        simp only [map_sub, map_mul, map_intCast, quotW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      have h1' := map_evalV3_quot φQ (ev ∘ Pw) f (ev ∘ xQ') (ev ∘ yQ') (ev ∘ vA)
      rw [hx, hy] at h1'; exact h1'.symm.trans (by funext i; rw [congrFun hf_van i]; simp)
    exact chow_le_divHom_v3 hd2 E0 denW chowW hE0 lam _ _ _ hchow_poly hdiscQ hvAQ (Stage2.mapV 3 φQ f) hfQ hf_vanQ
  rcases chow_moving_v3_at hd9 lam R_eff hR_deg e0 b he0_R hb_R Pw vA hM_det B3 hB3_inj m0 hq0_mod7 h0 h1
    0 E0 hE0.deg hE_le hR_disj_E0 hR_disj_B hE0_disj_B with ⟨hf0_ne, hdiv0⟩
  have hev0_eq : Stage2.mapV 3 (evalPS (7 * 0) (dvd_mul_right 7 0)) fA = Stage2.mapV 3 PowerSeries.constantCoeff fA := by
    funext e; change evalPSFun (7 * 0) (fA e) = PowerSeries.constantCoeff (fA e); rw [mul_zero, evalPSFun_zero_arg]
  have hfA0_eq : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (evalPS (7 * 0) (dvd_mul_right 7 0)) fA) =
      Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA) := by rw [hev0_eq]
  refine ⟨hfA0_eq ▸ hf0_ne, ?_⟩
  have hdiv_lhs : Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA))
      (hfA0_eq ▸ hf0_ne) =
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (evalPS (7 * 0) (dvd_mul_right 7 0)) fA)) hf0_ne := by
    congr 1; exact hfA0_eq.symm
  rw [hdiv_lhs, hdiv0]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp only [zero_mul, add_zero]

/-- Universal exact `divHom 3` certifier for a zero-residual cubic `F ∈ V 3 ℚ` (`B_P1*Z, A_P1, B_P2, A_P2, B_P3, A_P3*Z, A_P4`)! -/
lemma divHom_zeroRes_v3_eq {d : ℕ} (hd2 : 2 ≤ d) (lam : ℤ)
    (E0 : Stage2.Div ℚ_[7]) (denW : ℚ_[7]) (chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7])
    (hE0 : IsChowWDiv d E0 denW chowW)
    (pw0 qv0 vA0 : Fin d → ℚ)
    (hchow_poly :
      ∃ chowP : Polynomial (Polynomial ℚ_[7]),
        (∀ t c : ℚ_[7], chowW (-t) 1 c = (chowP.eval (Polynomial.C c)).eval t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ d) * (chowW (-t) 1 (lam : ℚ_[7]) / denW) =
          evalMonic (fun i => (pw0 i : ℚ_[7])) t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (d - 1)) *
          ((Polynomial.derivative chowP).eval (Polynomial.C (lam : ℚ_[7]))).eval t / denW =
          evalQuot (fun i => (qv0 i : ℚ_[7])) t))
    (hdiscQ : (quotMulMat pw0 (quotDeriv pw0)).det ≠ 0)
    (hvAQ : quotMul pw0 (quotDeriv pw0) vA0 = qv0)
    (F : Stage2.V 3 ℤ) (hFQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) F) ≠ 0)
    (hvanQ :
      let xQ0 : Fin d → ℚ := quotOne - quotW + ((lam - 1 : ℤ) : ℚ) • vA0
      let yQ0 : Fin d → ℚ := quotW - (lam : ℚ) • vA0
      evalV3_quot pw0 (Stage2.mapV 3 (Int.castRingHom ℚ) F) xQ0 yQ0 vA0 = 0)
    (pts : List (Disk11 × ℤ)) (hpts_nd : (pts.map Prod.fst).Nodup)
    (_hpts_pos : ∀ bk ∈ pts, (0 : ℤ) ≤ bk.2)
    (hpts_deg : (pts.map Prod.snd).sum + (d : ℤ) = 12)
    (hpts_ord : ∀ bk ∈ pts,
      E0 (Stage2.ptPlace (diskParamPt bk.1 0)) + bk.2 ≤
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) F)) hFQ
          (Stage2.ptPlace (diskParamPt bk.1 0))) :
    Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) F)) hFQ =
      E0 + (pts.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum := by
  let φ : ℚ →+* ℚ_[7] := Rat.castHom ℚ_[7]
  let FQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) F)
  have hFQ_eq : Stage2.mapV 3 φ (Stage2.mapV 3 (Int.castRingHom ℚ) F) = FQ := by funext e; simp [FQ, φ, Stage2.mapV]
  have hder : φ ∘ quotDeriv pw0 = quotDeriv (fun i => (pw0 i : ℚ_[7])) := by
    funext i; simp only [Function.comp, quotDeriv]; split_ifs <;> simp [φ]
  have hdisc7 : (quotMulMat (fun i => (pw0 i : ℚ_[7])) (quotDeriv (fun i => (pw0 i : ℚ_[7])))).det ≠ 0 := by
    have hm := map_quotMulMat φ pw0 (quotDeriv pw0); rw [hder] at hm
    have hd : (quotMulMat (fun i => (pw0 i : ℚ_[7])) (quotDeriv (fun i => (pw0 i : ℚ_[7])))).det =
        φ (quotMulMat pw0 (quotDeriv pw0)).det := by
      change (quotMulMat (φ ∘ pw0) (quotDeriv (fun i => (pw0 i : ℚ_[7])))).det = _
      rw [← hm]; exact (RingHom.map_det φ _).symm
    rw [hd]; exact (map_ne_zero φ).mpr hdiscQ
  have hvA7 : quotMul (fun i => (pw0 i : ℚ_[7])) (quotDeriv (fun i => (pw0 i : ℚ_[7]))) (fun i => (vA0 i : ℚ_[7])) =
      fun i => (qv0 i : ℚ_[7]) := by
    have h1 := map_quotMul φ pw0 (quotDeriv pw0) vA0; rw [hder, hvAQ] at h1; exact h1.symm
  have hvan7 : evalV3_quot (fun i => (pw0 i : ℚ_[7])) FQ
      (quotOne - quotW + ((lam - 1 : ℤ) : ℚ_[7]) • fun i => (vA0 i : ℚ_[7]))
      (quotW - (lam : ℚ_[7]) • fun i => (vA0 i : ℚ_[7])) (fun i => (vA0 i : ℚ_[7])) = 0 := by
    let xQ0 : Fin d → ℚ := quotOne - quotW + ((lam - 1 : ℤ) : ℚ) • vA0
    let yQ0 : Fin d → ℚ := quotW - (lam : ℚ) • vA0
    have hx : φ ∘ xQ0 = quotOne - quotW + ((lam - 1 : ℤ) : ℚ_[7]) • fun i => (vA0 i : ℚ_[7]) := by
      funext i; change φ ((quotOne : Fin d → ℚ) i - (quotW : Fin d → ℚ) i + ((lam - 1 : ℤ) : ℚ) * vA0 i) = _
      simp only [map_add, map_sub, map_mul, map_intCast, quotOne, quotConst, quotW, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [φ]
    have hy : φ ∘ yQ0 = quotW - (lam : ℚ_[7]) • fun i => (vA0 i : ℚ_[7]) := by
      funext i; change φ ((quotW : Fin d → ℚ) i - (lam : ℚ) * vA0 i) = _
      simp only [map_sub, map_mul, map_intCast, quotW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [φ]
    have h1 := map_evalV3_quot φ pw0 (Stage2.mapV 3 (Int.castRingHom ℚ) F) xQ0 yQ0 vA0
    rw [hx, hy, hFQ_eq, hvanQ] at h1; exact h1.symm.trans (by funext i; simp)
  have hE0_le : E0 ≤ Stage2.divHom 3 FQ hFQ :=
    chow_le_divHom_v3 hd2 E0 denW chowW hE0 lam _ _ _ hchow_poly hdisc7 hvA7 FQ hFQ hvan7
  have hsum_eval : ∀ (L : List (Disk11 × ℤ)), (L.map Prod.fst).Nodup → ∀ pl : Stage2.Place ℚ_[7],
      ((L.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum pl = 0 ∧
        ∀ bk ∈ L, pl ≠ Stage2.ptPlace (diskParamPt bk.1 0)) ∨
      (∃ bk ∈ L, pl = Stage2.ptPlace (diskParamPt bk.1 0) ∧
        (L.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum pl = bk.2) := by
    intro L hnd pl; induction L with
    | nil => exact Or.inl ⟨by simp, fun _ h => by simp at h⟩
    | cons a t ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases ih hnd.2 with ⟨ht0, htne⟩ | ⟨bk, hbk, hpl, htbk⟩
      · by_cases hpa : pl = Stage2.ptPlace (diskParamPt a.1 0)
        · refine Or.inr ⟨a, List.mem_cons_self .., hpa, ?_⟩
          rw [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.smul_apply, ht0, hpa,
            Finsupp.single_eq_same, smul_eq_mul, mul_one, add_zero]
        · refine Or.inl ⟨?_, fun bk hbk => ?_⟩
          · rw [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.smul_apply, ht0,
              Finsupp.single_eq_of_ne hpa, smul_zero, zero_add]
          · rcases List.mem_cons.mp hbk with rfl | ht; exact hpa; exact htne bk ht
      · refine Or.inr ⟨bk, List.mem_cons_of_mem _ hbk, hpl, ?_⟩
        have hne : pl ≠ Stage2.ptPlace (diskParamPt a.1 0) := fun h =>
          hnd.1 (List.mem_map.mpr ⟨bk, hbk, (ptPlace_diskParamPt_inj (h.symm.trans hpl)).1.symm⟩)
        rw [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.smul_apply, htbk,
          Finsupp.single_eq_of_ne hne, smul_zero, zero_add]
  have hle : E0 + (pts.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum ≤
      Stage2.divHom 3 FQ hFQ := fun pl => by
    rw [Finsupp.add_apply]
    rcases hsum_eval pts hpts_nd pl with ⟨h0, _⟩ | ⟨bk, hbk, rfl, hval⟩
    · rw [h0, add_zero]; exact hE0_le pl
    · rw [hval]; exact hpts_ord bk hbk
  have hdeg_pts : ∀ L : List (Disk11 × ℤ),
      Stage2.degDiv (L.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum =
        (L.map Prod.snd).sum := fun L => by
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, map_add, map_zsmul, Stage2.degDiv_single,
        Stage2.placeDeg_ptPlace, zsmul_eq_mul, mul_one, Nat.cast_one, Int.cast_id, ih]
  have hdeg_eq : Stage2.degDiv (E0 + (pts.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) =
      Stage2.degDiv (Stage2.divHom 3 FQ hFQ) := by
    rw [map_add, hE0.deg, hdeg_pts, Stage2.degDiv_divHom]; omega
  exact (Stage2.eq_of_le_of_degDiv_eq hle hdeg_eq).symm

/-! ## Section 7: `TruncSerQ` Lifting of `divXPowPS`, `chowVA`, and `chowMovingF` -/

def TruncSerQ.divXPow {N : ℕ} (k : ℕ) (s : TruncSerQ (N + k)) : TruncSerQ N :=
  ⟨fun i => s.coeff ⟨i.1 + k, by omega⟩⟩

def TruncSerQ.trunc {N M : ℕ} (hNM : N ≤ M) (s : TruncSerQ M) : TruncSerQ N :=
  ⟨fun i => s.coeff ⟨i.1, by omega⟩⟩

lemma toTruncSerQ7Hom_divXPowPS {N k : ℕ} (p : PowerSeries ℤ_[7])
    (hlt : ∀ j < k, PowerSeries.coeff j p = 0)
    (pQ : TruncSerQ (N + k)) (hpQ : toTruncSerQ7Hom (N + k) p = truncSerQToQ7 (N + k) pQ) :
    toTruncSerQ7Hom N (divXPowPS k p hlt) = truncSerQToQ7 N (TruncSerQ.divXPow k pQ) := by
  apply TruncSerQ7.ext; funext i
  change ((PowerSeries.coeff i.1 (divXPowPS k p hlt) : ℤ_[7]) : ℚ_[7]) = (pQ.coeff ⟨i.1 + k, by omega⟩ : ℚ_[7])
  rw [coeff_divXPowPS]
  exact congrArg (fun s : TruncSerQ7 (N + k) => s.coeff ⟨i.1 + k, by omega⟩) hpQ

lemma toTruncSerQ7_trunc {N M : ℕ} (hNM : N ≤ M) (p : PowerSeries ℤ_[7]) (pQ : TruncSerQ M)
    (h : toTruncSerQ7Hom M p = truncSerQToQ7 M pQ) :
    toTruncSerQ7Hom N p = truncSerQToQ7 N (TruncSerQ.trunc hNM pQ) := by
  apply TruncSerQ7.ext; funext i; exact congrArg (fun s : TruncSerQ7 M => s.coeff ⟨i.1, by omega⟩) h

lemma evalV3_quot_eq_of_mon_R {R : Type*} [CommRing R] {d : ℕ}
    (Pw : Fin d → R) (f : Stage2.V 3 R) (xQ yQ zQ : Fin d → R)
    (mon : Stage2.ReducedMon 3 → Fin d → R)
    (hmon : ∀ m i, quotMul Pw (quotMul Pw (quotPow Pw xQ m.1.1) (quotPow Pw yQ m.1.2.1))
      (quotPow Pw zQ m.1.2.2) i = mon m i)
    (i : Fin d) :
    evalV3_quot Pw f xQ yQ zQ i = ∑ m : Stage2.ReducedMon 3, f m * mon m i :=
  Finset.sum_congr rfl fun m _ => by rw [hmon m i]

def wQ9_P0 : TruncSerQ 9 := ⟨![0, 0, 1, -1, 3, -8, 23, -72, 228]⟩
def wQ4_P6 : TruncSerQ 4 := ⟨![(3 : ℚ) / 5, (7 : ℚ) / 5, (-1256 : ℚ) / 125, (526731 : ℚ) / 3125]⟩

lemma toTruncSerQ7_P0_9 :
    toTruncSerQ7Hom 9 (diskSpec .P0).xPS = truncSerQToQ7 9 1 ∧
    toTruncSerQ7Hom 9 (diskSpec .P0).yPS = truncSerQToQ7 9 (TruncSerQ.lin 9 0) ∧
    toTruncSerQ7Hom 9 (diskSpec .P0).zPS = truncSerQToQ7 9 wQ9_P0 :=
  ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW],
   toTruncSerQ7_lin_eq_lift _ 0 (by simp [diskSpec]),
   toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 9) (diskSpec .P0) 0 wQ9_P0
     (by simp [wQ9_P0, diskSpec, DiskSpec.w0]) (by dsimp only [diskSpec]; decide +kernel) (by simp [diskSpec])⟩

lemma toTruncSerQ7_P6_4 :
    toTruncSerQ7Hom 4 (diskSpec .P6).xPS = truncSerQToQ7 4 1 ∧
    toTruncSerQ7Hom 4 (diskSpec .P6).yPS = truncSerQToQ7 4 wQ4_P6 ∧
    toTruncSerQ7Hom 4 (diskSpec .P6).zPS = truncSerQToQ7 4 (TruncSerQ.lin 4 ((2 : ℚ) / 5)) :=
  ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW],
   toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 4) (diskSpec .P6) ((2 : ℚ) / 5) wQ4_P6
     (by simpa [wQ4_P6, DiskSpec.w0, diskSpec] using rat_coords_P6.2.1.symm)
     (by dsimp only [diskSpec]; decide +kernel) (by simpa [diskSpec] using rat_coords_P6.2.2.symm),
   toTruncSerQ7_lin_eq_lift _ ((2 : ℚ) / 5) (by simpa [diskSpec] using rat_coords_P6.2.2.symm)⟩

/-- Division-free `TruncSerQ` quotient verifier: `denQ * qQ = numQ` implies `num * invUnitPS den = qQ`! -/
lemma toTruncSerQ7_mul_invUnitPS_eq {r : ℕ} (num den : PowerSeries ℤ_[7])
    (hden : PadicInt.toZMod (PowerSeries.constantCoeff den) ≠ 0)
    (numQ denQ qQ : TruncSerQ r)
    (hnum : toTruncSerQ7Hom r num = truncSerQToQ7 r numQ)
    (hdenQ : toTruncSerQ7Hom r den = truncSerQToQ7 r denQ)
    (hmul : denQ * qQ = numQ) :
    toTruncSerQ7Hom r (num * invUnitPS den hden) = truncSerQToQ7 r qQ := by
  have hinv : toTruncSerQ7Hom r (invUnitPS den hden) * toTruncSerQ7Hom r den = 1 := by
    rw [← map_mul, invUnitPS_mul, map_one]
  calc toTruncSerQ7Hom r (num * invUnitPS den hden)
      = toTruncSerQ7Hom r (invUnitPS den hden) * truncSerQToQ7 r numQ := by rw [map_mul, mul_comm, hnum]
    _ = toTruncSerQ7Hom r (invUnitPS den hden) * (toTruncSerQ7Hom r den * truncSerQToQ7 r qQ) := by
          rw [← hmul, map_mul, hdenQ]
    _ = (toTruncSerQ7Hom r (invUnitPS den hden) * toTruncSerQ7Hom r den) * truncSerQToQ7 r qQ := by ring
    _ = truncSerQToQ7 r qQ := by rw [hinv, one_mul]

/-- Division-free `toTruncSerQ7_t2PwQv` (ZERO `invDQ` needed!). -/
lemma toTruncSerQ7_t2PwQv_mul {r : ℕ} (Q : Disk11) (lam : ℤ)
    (xQ yQ zQ : TruncSerQ r)
    (hcoords : toTruncSerQ7Hom r (diskSpec Q).xPS = truncSerQToQ7 r xQ ∧
               toTruncSerQ7Hom r (diskSpec Q).yPS = truncSerQToQ7 r yQ ∧
               toTruncSerQ7Hom r (diskSpec Q).zPS = truncSerQToQ7 r zQ)
    (pwQ qvQ : Fin 3 → TruncSerQ r)
    (hpw : ∀ i : Fin 3,
      let L : TruncSerQ r := (lam : TruncSerQ r)
      t2DenW xQ yQ zQ * pwQ i =
        (![-(t2E3yw xQ yQ zQ + L * qcT2M12w xQ yQ zQ + L ^ 2 * qcT2M21w xQ yQ zQ + L ^ 3 * t2E3w xQ yQ zQ),
           t2E2yw xQ yQ zQ + L * qcT2M11w xQ yQ zQ + L ^ 2 * t2E2w xQ yQ zQ,
           -(t2E1yw xQ yQ zQ + L * t2E1w xQ yQ zQ)] : Fin 3 → TruncSerQ r) i)
    (hqv : ∀ i : Fin 3,
      let L : TruncSerQ r := (lam : TruncSerQ r)
      t2DenW xQ yQ zQ * qvQ i =
        (![qcT2M12w xQ yQ zQ + 2 * L * qcT2M21w xQ yQ zQ + 3 * L ^ 2 * t2E3w xQ yQ zQ,
           -(qcT2M11w xQ yQ zQ + 2 * L * t2E2w xQ yQ zQ),
           t2E1w xQ yQ zQ] : Fin 3 → TruncSerQ r) i) :
    (∀ i : Fin 3, toTruncSerQ7Hom r (t2PwPS Q lam i) = truncSerQToQ7 r (pwQ i)) ∧
    (∀ i : Fin 3, toTruncSerQ7Hom r (t2QvPS Q lam i) = truncSerQToQ7 r (qvQ i)) := by
  rcases hcoords with ⟨hx, hy, hz⟩
  have hden : toTruncSerQ7Hom r (t2DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) =
      truncSerQToQ7 r (t2DenW xQ yQ zQ) := by
    simp only [t2DenW, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have hL : toTruncSerQ7Hom r (PowerSeries.C (lam : ℤ_[7])) = truncSerQToQ7 r (lam : TruncSerQ r) := by
    rw [map_intCast (PowerSeries.C (R := ℤ_[7])) lam, map_intCast, map_intCast]
  have he1y : toTruncSerQ7Hom r (t2E1yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (t2E1yw xQ yQ zQ) := by
    simp only [t2E1yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have he1z : toTruncSerQ7Hom r (t2E1w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (t2E1w xQ yQ zQ) := by
    simp only [t2E1w, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have he2y : toTruncSerQ7Hom r (t2E2yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (t2E2yw xQ yQ zQ) := by
    simp only [t2E2yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have he2z : toTruncSerQ7Hom r (t2E2w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (t2E2w xQ yQ zQ) := by
    simp only [t2E2w, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have hm11 : toTruncSerQ7Hom r (qcT2M11w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (qcT2M11w xQ yQ zQ) := by
    simp only [qcT2M11w, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have he3y : toTruncSerQ7Hom r (t2E3yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (t2E3yw xQ yQ zQ) := by
    simp only [t2E3yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have hm12 : toTruncSerQ7Hom r (qcT2M12w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (qcT2M12w xQ yQ zQ) := by
    simp only [qcT2M12w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have hm21 : toTruncSerQ7Hom r (qcT2M21w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (qcT2M21w xQ yQ zQ) := by
    simp only [qcT2M21w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have he3z : toTruncSerQ7Hom r (t2E3w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = truncSerQToQ7 r (t2E3w xQ yQ zQ) := by
    simp only [t2E3w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact toTruncSerQ7_mul_invUnitPS_eq _ _ (t2DenW_toZMod_ne_zero Q) _ _ _
        (by simp only [Matrix.cons_val_zero, map_neg, map_add, map_mul, map_pow, he3y, hm12, hm21, he3z, hL]) hden (hpw 0)
    · exact toTruncSerQ7_mul_invUnitPS_eq _ _ (t2DenW_toZMod_ne_zero Q) _ _ _
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_mul, map_pow, he2y, hm11, he2z, hL]) hden (hpw 1)
    · exact toTruncSerQ7_mul_invUnitPS_eq _ _ (t2DenW_toZMod_ne_zero Q) _ _ _
        (by simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_neg, map_add, map_mul, he1y, he1z, hL]) hden (hpw 2)
  · fin_cases i
    · exact toTruncSerQ7_mul_invUnitPS_eq _ _ (t2DenW_toZMod_ne_zero Q) _ _ _
        (by simp only [Matrix.cons_val_zero, map_add, map_mul, map_pow, map_ofNat, hm12, hm21, he3z, hL]) hden (hqv 0)
    · exact toTruncSerQ7_mul_invUnitPS_eq _ _ (t2DenW_toZMod_ne_zero Q) _ _ _
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_neg, map_add, map_mul, map_ofNat, hm11, he2z, hL]) hden (hqv 1)
    · exact toTruncSerQ7_mul_invUnitPS_eq _ _ (t2DenW_toZMod_ne_zero Q) _ _ _
        (by simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; exact he1z) hden (hqv 2)

/-- Division-free `toTruncSerQ7_t3PwQv` (ZERO `invDQ` needed!). -/
lemma toTruncSerQ7_t3PwQv_mul {r : ℕ} (Q : Disk11) (lam : ℤ)
    (xQ yQ zQ : TruncSerQ r) (gQ : Fin 15 → TruncSerQ r)
    (hcoords : toTruncSerQ7Hom r (diskSpec Q).xPS = truncSerQToQ7 r xQ ∧
               toTruncSerQ7Hom r (diskSpec Q).yPS = truncSerQToQ7 r yQ ∧
               toTruncSerQ7Hom r (diskSpec Q).zPS = truncSerQToQ7 r zQ)
    (hgQ : ∀ k : Fin 15, qcEvalDeg5 (qcT3CwVec 0) xQ yQ zQ * gQ k = qcEvalDeg5 (qcT3CwVec k) xQ yQ zQ)
    (pwQ qvQ : Fin 4 → TruncSerQ r)
    (hpw : ∀ i : Fin 4,
      let L : TruncSerQ r := (lam : TruncSerQ r)
      (![gQ 14 + L * gQ 13 + L ^ 2 * gQ 11 + L ^ 3 * gQ 8 + L ^ 4 * gQ 4,
         -(gQ 12 + L * gQ 10 + L ^ 2 * gQ 7 + L ^ 3 * gQ 3),
         gQ 9 + L * gQ 6 + L ^ 2 * gQ 2,
         -(gQ 5 + L * gQ 1)] : Fin 4 → TruncSerQ r) i = pwQ i)
    (hqv : ∀ i : Fin 4,
      let L : TruncSerQ r := (lam : TruncSerQ r)
      (![-(gQ 13 + 2 * L * gQ 11 + 3 * L ^ 2 * gQ 8 + 4 * L ^ 3 * gQ 4),
         gQ 10 + 2 * L * gQ 7 + 3 * L ^ 2 * gQ 3,
         -(gQ 6 + 2 * L * gQ 2),
         gQ 1] : Fin 4 → TruncSerQ r) i = qvQ i) :
    (∀ i : Fin 4, toTruncSerQ7Hom r (t3PwPS Q lam i) = truncSerQToQ7 r (pwQ i)) ∧
    (∀ i : Fin 4, toTruncSerQ7Hom r (t3QvPS Q lam i) = truncSerQToQ7 r (qvQ i)) := by
  rcases hcoords with ⟨hx, hy, hz⟩
  have hev5 : ∀ cs : Fin 18 → ℤ, toTruncSerQ7Hom r (qcEvalDeg5 cs (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) =
      truncSerQToQ7 r (qcEvalDeg5 cs xQ yQ zQ) := fun cs => by
    rw [map_qcEvalDeg5_fn (toTruncSerQ7Hom r) (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _),
      map_qcEvalDeg5_fn (truncSerQToQ7 r) (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _), hx, hy, hz]
  have hL : toTruncSerQ7Hom r (PowerSeries.C (lam : ℤ_[7])) = truncSerQToQ7 r (lam : TruncSerQ r) := by
    rw [map_intCast (PowerSeries.C (R := ℤ_[7])) lam, map_intCast, map_intCast]
  have hg : ∀ k : Fin 15, toTruncSerQ7Hom r (qcEvalDeg5 (qcT3CwVec k) (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS *
      invUnitPS (qcT3DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) (t3DenW_toZMod_ne_zero Q)) =
      truncSerQToQ7 r (gQ k) := fun k =>
    toTruncSerQ7_mul_invUnitPS_eq _ _ (t3DenW_toZMod_ne_zero Q) _ _ _ (hev5 _) (by unfold qcT3DenW; exact hev5 _) (hgQ k)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [← hpw i]; fin_cases i
    · change toTruncSerQ7Hom r (_ + _ + _ + _ + _) =
        truncSerQToQ7 r (gQ 14 + (lam : TruncSerQ r) * gQ 13 + (lam : TruncSerQ r) ^ 2 * gQ 11 +
          (lam : TruncSerQ r) ^ 3 * gQ 8 + (lam : TruncSerQ r) ^ 4 * gQ 4)
      simp only [map_add, map_mul, map_pow, hL, hg]
    · change toTruncSerQ7Hom r (-(_ + _ + _ + _)) =
        truncSerQToQ7 r (-(gQ 12 + (lam : TruncSerQ r) * gQ 10 + (lam : TruncSerQ r) ^ 2 * gQ 7 +
          (lam : TruncSerQ r) ^ 3 * gQ 3))
      simp only [map_neg, map_add, map_mul, map_pow, hL, hg]
    · change toTruncSerQ7Hom r (_ + _ + _) =
        truncSerQToQ7 r (gQ 9 + (lam : TruncSerQ r) * gQ 6 + (lam : TruncSerQ r) ^ 2 * gQ 2)
      simp only [map_add, map_mul, map_pow, hL, hg]
    · change toTruncSerQ7Hom r (-(_ + _)) =
        truncSerQToQ7 r (-(gQ 5 + (lam : TruncSerQ r) * gQ 1))
      simp only [map_neg, map_add, map_mul, hL, hg]
  · rw [← hqv i]; fin_cases i
    · change toTruncSerQ7Hom r (-(_ + _ + _ + _)) =
        truncSerQToQ7 r (-(gQ 13 + 2 * (lam : TruncSerQ r) * gQ 11 + 3 * (lam : TruncSerQ r) ^ 2 * gQ 8 +
          4 * (lam : TruncSerQ r) ^ 3 * gQ 4))
      simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, hL, hg]
    · change toTruncSerQ7Hom r (_ + _ + _) =
        truncSerQToQ7 r (gQ 10 + 2 * (lam : TruncSerQ r) * gQ 7 + 3 * (lam : TruncSerQ r) ^ 2 * gQ 3)
      simp only [map_add, map_mul, map_pow, map_ofNat, hL, hg]
    · change toTruncSerQ7Hom r (-(_ + _)) =
        truncSerQToQ7 r (-(gQ 6 + 2 * (lam : TruncSerQ r) * gQ 2))
      simp only [map_neg, map_add, map_mul, map_ofNat, hL, hg]
    · exact hg 1

/-- Division-free `toTruncSerQ7_chowVA` (ZERO `invUQ` needed!). -/
lemma toTruncSerQ7_chowVA {d r K : ℕ} (Pw Qv : Fin d → PowerSeries ℤ_[7])
    (hD_lt : ∀ k < r, PowerSeries.coeff k (quotMulMat Pw (quotDeriv Pw)).det = 0)
    (hD_unit : PadicInt.toZMod (PowerSeries.coeff r (quotMulMat Pw (quotDeriv Pw)).det) ≠ 0)
    (hR_lt : ∀ i, ∀ k < r, PowerSeries.coeff k (quotAdj Pw (quotDeriv Pw) Qv i) = 0)
    (pwQ qvQ : Fin d → TruncSerQ (K + r))
    (hPwQ : ∀ i, toTruncSerQ7Hom (K + r) (Pw i) = truncSerQToQ7 (K + r) (pwQ i))
    (hQvQ : ∀ i, toTruncSerQ7Hom (K + r) (Qv i) = truncSerQToQ7 (K + r) (qvQ i))
    (vaQ : Fin d → TruncSerQ K)
    (hvaQ : ∀ i, TruncSerQ.divXPow r (quotMulMat pwQ (quotDeriv pwQ)).det * vaQ i =
      TruncSerQ.divXPow r (quotAdj pwQ (quotDeriv pwQ) qvQ i)) :
    ∀ i, toTruncSerQ7Hom K (chowVA r Pw Qv hD_lt hD_unit hR_lt i) = truncSerQToQ7 K (vaQ i) := by
  have hder_map : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (p : Fin d → R),
      φ ∘ quotDeriv p = quotDeriv (φ ∘ p) := fun φ p => by
    funext i; simp only [Function.comp, quotDeriv]; split_ifs <;> simp
  have hdet_map : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (p : Fin d → R),
      φ (quotMulMat p (quotDeriv p)).det = (quotMulMat (φ ∘ p) (quotDeriv (φ ∘ p))).det := fun φ p => by
    rw [RingHom.map_det φ (quotMulMat p (quotDeriv p))]
    have hm := map_quotMulMat φ p (quotDeriv p); rw [hder_map φ p] at hm; exact congrArg Matrix.det hm
  have hadj_map : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (p q : Fin d → R) (i : Fin d),
      φ (quotAdj p (quotDeriv p) q i) = quotAdj (φ ∘ p) (quotDeriv (φ ∘ p)) (φ ∘ q) i := fun φ p q i => by
    unfold quotAdj; have hm := map_quotMulMat φ p (quotDeriv p); rw [hder_map φ p] at hm
    change φ ((quotMulMat p (quotDeriv p)).adjugate.mulVec q i) = _
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := congrFun (congrFun (RingHom.map_adjugate φ (quotMulMat p (quotDeriv p))) i) j
    have ha' : φ ((quotMulMat p (quotDeriv p)).adjugate i j) = (quotMulMat (φ ∘ p) (quotDeriv (φ ∘ p))).adjugate i j := by
      simpa [RingHom.mapMatrix_apply, Matrix.map_apply, hm] using ha
    rw [ha']; rfl
  have hD_Q : toTruncSerQ7Hom (K + r) (quotMulMat Pw (quotDeriv Pw)).det =
      truncSerQToQ7 (K + r) (quotMulMat pwQ (quotDeriv pwQ)).det := by
    rw [hdet_map (toTruncSerQ7Hom (K + r)) Pw,
      show toTruncSerQ7Hom (K + r) ∘ Pw = truncSerQToQ7 (K + r) ∘ pwQ from funext hPwQ,
      ← hdet_map (truncSerQToQ7 (K + r)) pwQ]
  have hR_Q : ∀ i, toTruncSerQ7Hom (K + r) (quotAdj Pw (quotDeriv Pw) Qv i) =
      truncSerQToQ7 (K + r) (quotAdj pwQ (quotDeriv pwQ) qvQ i) := fun i => by
    rw [hadj_map (toTruncSerQ7Hom (K + r)) Pw Qv i,
      show toTruncSerQ7Hom (K + r) ∘ Pw = truncSerQToQ7 (K + r) ∘ pwQ from funext hPwQ,
      show toTruncSerQ7Hom (K + r) ∘ Qv = truncSerQToQ7 (K + r) ∘ qvQ from funext hQvQ,
      ← hadj_map (truncSerQToQ7 (K + r)) pwQ qvQ i]
  let u := divXPowPS r (quotMulMat Pw (quotDeriv Pw)).det hD_lt
  have hu_K : toTruncSerQ7Hom K u = truncSerQToQ7 K (TruncSerQ.divXPow r (quotMulMat pwQ (quotDeriv pwQ)).det) :=
    toTruncSerQ7Hom_divXPowPS _ hD_lt _ hD_Q
  have hu_cc : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hD_unit
  intro i
  change toTruncSerQ7Hom K (invUnitPS u hu_cc * divXPowPS r (quotAdj Pw (quotDeriv Pw) Qv i) (hR_lt i)) = _
  rw [mul_comm]
  exact toTruncSerQ7_mul_invUnitPS_eq _ u hu_cc _ _ (vaQ i) (toTruncSerQ7Hom_divXPowPS _ (hR_lt i) _ (hR_Q i)) hu_K (hvaQ i)

/-- Division-free `toTruncSerQ7_chowMovingF` (ZERO `invDetQ` needed!). -/
lemma toTruncSerQ7_chowMovingF {d K : ℕ} (lam : ℤ)
    (Pw vA : Fin d → PowerSeries ℤ_[7]) (e0Z : Stage2.V 3 ℤ) (bZ : Fin d → Stage2.V 3 ℤ)
    (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat lam Pw vA
      (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s))).det) ≠ 0)
    (pwQ vaQ : Fin d → TruncSerQ K)
    (hPwQ : ∀ i, toTruncSerQ7Hom K (Pw i) = truncSerQToQ7 K (pwQ i))
    (hVAQ : ∀ i, toTruncSerQ7Hom K (vA i) = truncSerQToQ7 K (vaQ i))
    (MQ : Matrix (Fin d) (Fin d) (TruncSerQ K))
    (rhsQ betaQ : Fin d → TruncSerQ K) (fAQ : Stage2.V 3 (TruncSerQ K))
    (hMQ :
      let xQQ : Fin d → TruncSerQ K := quotOne - quotW + ((lam - 1 : ℤ) : TruncSerQ K) • vaQ
      let yQQ : Fin d → TruncSerQ K := quotW - ((lam : ℤ) : TruncSerQ K) • vaQ
      ∀ i j, evalV3_quot pwQ (Stage2.mapV 3 (Int.castRingHom (TruncSerQ K)) (bZ j)) xQQ yQQ vaQ i = MQ i j)
    (hrhsQ :
      let xQQ : Fin d → TruncSerQ K := quotOne - quotW + ((lam - 1 : ℤ) : TruncSerQ K) • vaQ
      let yQQ : Fin d → TruncSerQ K := quotW - ((lam : ℤ) : TruncSerQ K) • vaQ
      ∀ i, -evalV3_quot pwQ (Stage2.mapV 3 (Int.castRingHom (TruncSerQ K)) e0Z) xQQ yQQ vaQ i = rhsQ i)
    (hsolQ : MQ *ᵥ betaQ = rhsQ)
    (hfAQ : ∀ e, (e0Z e : TruncSerQ K) + ∑ s : Fin d, betaQ s * (bZ s e : TruncSerQ K) = fAQ e) :
    ∀ e, toTruncSerQ7Hom K (chowMovingF lam Pw vA (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)
      (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) hM_det e) = truncSerQToQ7 K (fAQ e) := by
  let xQ := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
  let yQ := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
  let xQQ : Fin d → TruncSerQ K := quotOne - quotW + ((lam - 1 : ℤ) : TruncSerQ K) • vaQ
  let yQQ : Fin d → TruncSerQ K := quotW - ((lam : ℤ) : TruncSerQ K) • vaQ
  have hPw_eq : toTruncSerQ7Hom K ∘ Pw = truncSerQToQ7 K ∘ pwQ := funext hPwQ
  have hVA_eq : toTruncSerQ7Hom K ∘ vA = truncSerQToQ7 K ∘ vaQ := funext hVAQ
  have hCint : ∀ n : ℤ, toTruncSerQ7Hom K (PowerSeries.C (n : ℤ_[7])) = truncSerQToQ7 K (n : TruncSerQ K) := fun n => by
    rw [map_intCast (PowerSeries.C (R := ℤ_[7])) n, map_intCast, map_intCast]
  have hxQ_eq : toTruncSerQ7Hom K ∘ xQ = truncSerQToQ7 K ∘ xQQ := by
    funext i
    change toTruncSerQ7Hom K ((quotOne : Fin d → PowerSeries ℤ_[7]) i - (quotW : Fin d → PowerSeries ℤ_[7]) i +
      PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) * vA i) =
      truncSerQToQ7 K ((quotOne : Fin d → TruncSerQ K) i - (quotW : Fin d → TruncSerQ K) i +
        ((lam - 1 : ℤ) : TruncSerQ K) * vaQ i)
    simp only [map_add, map_sub, map_mul, hCint, hVAQ i, quotOne, quotConst, quotW]
    split_ifs <;> simp
  have hyQ_eq : toTruncSerQ7Hom K ∘ yQ = truncSerQToQ7 K ∘ yQQ := by
    funext i
    change toTruncSerQ7Hom K ((quotW : Fin d → PowerSeries ℤ_[7]) i - PowerSeries.C (lam : ℤ_[7]) * vA i) =
      truncSerQToQ7 K ((quotW : Fin d → TruncSerQ K) i - ((lam : ℤ) : TruncSerQ K) * vaQ i)
    simp only [map_sub, map_mul, hCint, hVAQ i, quotW]
    split_ifs <;> simp
  have hCv : ∀ v : Stage2.V 3 ℤ,
      Stage2.mapV 3 (toTruncSerQ7Hom K) (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) v)) =
      Stage2.mapV 3 (truncSerQToQ7 K) (Stage2.mapV 3 (Int.castRingHom (TruncSerQ K)) v) := fun v => by
    funext e; simp only [Stage2.mapV, eq_intCast]; exact hCint (v e)
  let A := chowEvalMat lam Pw vA (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s))
  let rhs : Fin d → PowerSeries ℤ_[7] := fun i =>
    -evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)) xQ yQ vA i
  have hA_eq : ∀ i j, toTruncSerQ7Hom K (A i j) = truncSerQToQ7 K (MQ i j) := fun i j => by
    have h1 := congrFun (map_evalV3_quot (toTruncSerQ7Hom K) Pw
      (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ j))) xQ yQ vA) i
    have h2 := congrFun (map_evalV3_quot (truncSerQToQ7 K) pwQ
      (Stage2.mapV 3 (Int.castRingHom (TruncSerQ K)) (bZ j)) xQQ yQQ vaQ) i
    rw [hPw_eq, hxQ_eq, hyQ_eq, hVA_eq, hCv] at h1
    exact (h1.trans h2.symm).trans (congrArg (truncSerQToQ7 K) (hMQ i j))
  have hb_eq : ∀ i, toTruncSerQ7Hom K (rhs i) = truncSerQToQ7 K (rhsQ i) := fun i => by
    change toTruncSerQ7Hom K (-evalV3_quot Pw _ xQ yQ vA i) = truncSerQToQ7 K (rhsQ i); rw [map_neg]
    have h1 := congrFun (map_evalV3_quot (toTruncSerQ7Hom K) Pw
      (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z)) xQ yQ vA) i
    have h2 := congrFun (map_evalV3_quot (truncSerQToQ7 K) pwQ
      (Stage2.mapV 3 (Int.castRingHom (TruncSerQ K)) e0Z) xQQ yQQ vaQ) i
    rw [hPw_eq, hxQ_eq, hyQ_eq, hVA_eq, hCv] at h1
    rw [← hrhsQ i, map_neg]; exact congrArg Neg.neg (h1.trans h2.symm)
  let x := solveMatPS A hM_det rhs
  let M7 : Matrix (Fin d) (Fin d) (TruncSerQ7 K) := fun i j => truncSerQToQ7 K (MQ i j)
  have hx_mul : M7 *ᵥ (fun j => toTruncSerQ7Hom K (x j)) = fun i => truncSerQToQ7 K (rhsQ i) := by
    funext i
    have h1 := congrArg (toTruncSerQ7Hom K) (congrFun (mulVec_solveMatPS A hM_det rhs) i)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hA_eq, hb_eq, M7] at h1 ⊢; exact h1
  have hb_mul : M7 *ᵥ (fun j => truncSerQToQ7 K (betaQ j)) = fun i => truncSerQToQ7 K (rhsQ i) := by
    funext i; rw [← hsolQ]; simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, M7]
  have hdiff : M7 *ᵥ ((fun j => toTruncSerQ7Hom K (x j)) - (fun j => truncSerQToQ7 K (betaQ j))) = 0 := by
    rw [Matrix.mulVec_sub, hx_mul, hb_mul, sub_self]
  have hadj := congrArg (M7.adjugate.mulVec) hdiff
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
  have hdetA : M7.det = toTruncSerQ7Hom K A.det := by
    rw [RingHom.map_det (toTruncSerQ7Hom K) A]; congr 1; apply Matrix.ext; intro i j; exact (hA_eq i j).symm
  have hdet7 : M7.det * toTruncSerQ7Hom K (invUnitPS A.det hM_det) = 1 := by
    rw [hdetA, ← map_mul, mul_comm, invUnitPS_mul, map_one]
  have hbeta : ∀ s, toTruncSerQ7Hom K (x s) = truncSerQToQ7 K (betaQ s) := fun s => by
    set ds : TruncSerQ7 K := ((fun j => toTruncSerQ7Hom K (x j)) - (fun j => truncSerQToQ7 K (betaQ j))) s
    have hs : M7.det * ds = 0 := congrFun hadj s
    have h0 : ds = 0 := by
      calc ds = (M7.det * toTruncSerQ7Hom K (invUnitPS A.det hM_det)) * ds := by rw [hdet7, one_mul]
        _ = toTruncSerQ7Hom K (invUnitPS A.det hM_det) * (M7.det * ds) := by ring
        _ = 0 := by rw [hs, mul_zero]
    exact sub_eq_zero.mp h0
  intro e; rw [← hfAQ e]
  change toTruncSerQ7Hom K ((Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z) +
    ∑ s : Fin d, x s • Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s))) e) = _
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul,
    Stage2.mapV, eq_intCast, hCint, hbeta]

/-! ## Shared Occupied-Disk Helpers (Hoisted from `OccP0..P6`) -/

lemma toModSerN5_of_toModSer5 {f : PowerSeries ℤ_[7]} {s : ModSer5} (h : toModSer5 f = s) :
    toModSerN 5 f = ⟨![s.c0, s.c1, s.c2, s.c3, s.c4]⟩ := by
  apply ModSerN.ext; funext i; fin_cases i <;> rw [← h] <;> rfl

lemma toModSerN_trunc_occ {N M : ℕ} (hNM : N ≤ M) {f : PowerSeries ℤ_[7]} {s : ModSerN M}
    (h : toModSerN M f = s) :
    toModSerN N f = ⟨fun i => s.coeff ⟨i.1, Nat.lt_of_lt_of_le i.2 hNM⟩⟩ := by
  apply ModSerN.ext; funext i; exact congrArg (fun t : ModSerN M => t.coeff ⟨i.1, Nat.lt_of_lt_of_le i.2 hNM⟩) h

lemma qcT2ChowW_homog_occ (x y z s a b c : ℚ_[7]) :
    qcT2ChowW (s * a) (s * b) (s * c) x y z = s ^ 3 * qcT2ChowW a b c x y z := by
  unfold qcT2ChowW; ring

lemma qcT2ChowW_poly_b_occ (x y z : ℚ_[7]) :
    ∃ qB : Polynomial ℚ_[7], ∀ b : ℚ_[7], qcT2ChowW 1 b (-3) x y z = qB.eval b := by
  refine ⟨Polynomial.C (t2DenW x y z - 3 * t2E1w x y z + 9 * t2E2w x y z - 27 * t2E3w x y z) +
    Polynomial.C (t2E1yw x y z - 3 * qcT2M11w x y z + 9 * qcT2M21w x y z) * Polynomial.X +
    Polynomial.C (t2E2yw x y z - 3 * qcT2M12w x y z) * Polynomial.X ^ 2 +
    Polynomial.C (t2E3yw x y z) * Polynomial.X ^ 3, fun b => ?_⟩
  simp only [qcT2ChowW, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]; ring

lemma divFuncRaw_npow (u : (Stage2.QfFuncField ℚ_[7])ˣ) : ∀ n : ℕ,
    Stage2.divFuncRaw (u ^ n) = (n : ℤ) • Stage2.divFuncRaw u
  | 0 => by simp [Stage2.divFuncRaw_one]
  | n + 1 => by rw [pow_succ, Stage2.divFuncRaw_mul, divFuncRaw_npow u n, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]

lemma divFuncRaw_zpow (u : (Stage2.QfFuncField ℚ_[7])ˣ) : ∀ e : ℤ,
    Stage2.divFuncRaw (u ^ e) = e • Stage2.divFuncRaw u
  | Int.ofNat n => by simpa using divFuncRaw_npow u n
  | Int.negSucc n => by
    rw [zpow_negSucc, Stage2.divFuncRaw_inv, divFuncRaw_npow, Int.negSucc_eq, neg_zsmul]; rfl

lemma divFuncRaw_toFuncFieldUnit_eq (d : ℕ) (f : Stage2.V d ℚ_[7]) (hf : f ≠ 0) :
    Stage2.divFuncRaw (Stage2.toFuncFieldUnit d f hf) = Stage2.divHom d f hf - (d : ℤ) • Stage2.H_Z ℚ_[7] := by
  unfold Stage2.divHom; rw [← natCast_zsmul]; abel

lemma truncSerQ_natCast {N : ℕ} (n : ℕ) : (n : TruncSerQ N) = TruncSerQ.ofConst N (n : ℚ) := by
  induction n with
  | zero => apply TruncSerQ.ext; funext i; simp [TruncSerQ.ofConst]; rfl
  | succ k ih =>
    rw [Nat.cast_succ, ih]; apply TruncSerQ.ext; funext i
    change (if i.1 = 0 then (k : ℚ) else 0) + (if i.1 = 0 then (1 : ℚ) else 0) = if i.1 = 0 then ((k + 1 : ℕ) : ℚ) else 0
    split_ifs <;> simp

lemma truncSerQ_ofNat {N n : ℕ} [n.AtLeastTwo] :
    (OfNat.ofNat n : TruncSerQ N) = TruncSerQ.ofConst N (OfNat.ofNat n : ℚ) := by
  rw [← Nat.cast_ofNat (R := TruncSerQ N) (n := n), ← Nat.cast_ofNat (R := ℚ) (n := n)]; exact truncSerQ_natCast (OfNat.ofNat n)

lemma truncSerQ_intCast {N : ℕ} (z : ℤ) : (z : TruncSerQ N) = TruncSerQ.ofConst N (z : ℚ) := by
  cases z with
  | ofNat n => simpa using truncSerQ_natCast (N := N) n
  | negSucc n =>
    rw [Int.cast_negSucc, truncSerQ_natCast]; apply TruncSerQ.ext; funext i
    change -((TruncSerQ.ofConst N ((n + 1 : ℕ) : ℚ)).coeff i) = (TruncSerQ.ofConst N (Int.negSucc n : ℚ)).coeff i
    simp only [TruncSerQ.ofConst]; split_ifs <;> simp

lemma modSerN_natCast {N : ℕ} (n : ℕ) : (n : ModSerN N) = ModSerN.ofConst N (n : ZMod (7 ^ 5)) := by
  induction n with
  | zero => apply ModSerN.ext; funext i; simp [ModSerN.ofConst]
  | succ k ih =>
    rw [Nat.cast_succ, ih]; apply ModSerN.ext; funext i; simp only [ModSerN.add_coeff, ModSerN.ofConst_coeff, ModSerN.one_coeff]
    split_ifs <;> simp

lemma modSerN_ofNat {N n : ℕ} [n.AtLeastTwo] :
    (OfNat.ofNat n : ModSerN N) = ModSerN.ofConst N (OfNat.ofNat n : ZMod (7 ^ 5)) := by
  rw [← Nat.cast_ofNat (R := ModSerN N) (n := n), ← Nat.cast_ofNat (R := ZMod (7 ^ 5)) (n := n)]; exact modSerN_natCast (OfNat.ofNat n)

lemma modSerN_intCast {N : ℕ} (z : ℤ) : (z : ModSerN N) = ModSerN.ofConst N (z : ZMod (7 ^ 5)) := by
  cases z with
  | ofNat n => simpa using modSerN_natCast (N := N) n
  | negSucc n =>
    rw [Int.cast_negSucc, modSerN_natCast]; apply ModSerN.ext; funext i; simp only [ModSerN.neg_coeff, ModSerN.ofConst_coeff]
    split_ifs <;> simp

lemma modSerN_eq_of_coeff {N : ℕ} {a b : ModSerN N} (h : ∀ i : Fin N, a.coeff i = b.coeff i) : a = b := by
  apply ModSerN.ext; funext i; exact h i

lemma truncSerQ_eq_of_coeff {N : ℕ} {a b : TruncSerQ N} (h : ∀ i : Fin N, a.coeff i = b.coeff i) : a = b := by
  apply TruncSerQ.ext; funext i; exact h i

lemma log7_mul_cancel_pow {a b c : ℚ_[7]} (hc : c ≠ 0) :
    log7 ((c * a) / (c * b)) = log7 (a / b) := by
  rw [mul_div_mul_left a b hc]

lemma toZModPow5_div_unit_ne {p q : PowerSeries ℤ_[7]}
    (hp : PadicInt.toZMod (PowerSeries.constantCoeff p) ≠ 0)
    (hq : PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0) (m : ℤ_[7]) :
    PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) p) ≠ 0 ∧
    PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) q) ≠ 0 :=
  ⟨by rw [toZMod_evalPS]; exact hp, by rw [toZMod_evalPS]; exact hq⟩

lemma mod5To49_log7_unit_div_N2 {p q : PowerSeries ℤ_[7]} {p2 q2 : ModSerN 2}
    (hp : PadicInt.toZMod (PowerSeries.constantCoeff p) ≠ 0)
    (hq : PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0)
    (hp2 : toModSerN 2 p = p2) (hq2 : toModSerN 2 q = q2) (m : ℤ_[7]) :
    let y := mod5To49 (PadicInt.toZModPow 5 m)
    mod5To49 (PadicInt.toZModPow 5 (log7 ((evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) /
      (evalPS (7 * m) (dvd_mul_right 7 m) q : ℚ_[7])))) =
    log7Mod49 ((mod5To49 (p2.coeff 0) + 7 * mod5To49 (p2.coeff 1) * y) *
      (mod5To49 (q2.coeff 0) + 7 * mod5To49 (q2.coeff 1) * y)⁻¹) := by
  have hu := toZModPow5_div_unit_ne hp hq m
  rw [mod5To49_log7_div_Z7 _ _ hu.1 hu.2, mod5To49_evalPS_seven_mul_N (by omega) hp2 m,
    mod5To49_evalPS_seven_mul_N (by omega) hq2 m]; rfl

lemma mod5To49_hensel_root (d : ℕ) (B : Disk11) (fA : Stage2.V d (PowerSeries ℤ_[7])) (m0 : ℤ_[7])
    (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0) (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff fA) B) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff fA) B))) ≠ 0)
    (m4 : ℕ) (s5 : ModSer5) (hm4 : PadicInt.toZModPow 4 m0 = (m4 : ZMod (7 ^ 4)))
    (hs5 : toModSer5 (henselRootPSFrom d fA B m0 h0 h1) = s5) (mm : ℤ_[7]) :
    mod5To49 (PadicInt.toZModPow 5 (m0 + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde d fA B m0 h0 h1))) =
      henselM49 m4 s5 (mod5To49 (PadicInt.toZModPow 5 mm)) := by
  have htilde : toModSerN 4 (henselRootPSFromTilde d fA B m0 h0 h1) = ⟨![s5.c1, s5.c2, s5.c3, s5.c4]⟩ := by
    have hlt : ∀ j < 1, PowerSeries.coeff j (henselRootPSFrom d fA B m0 h0 h1) = 0 := fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact constantCoeff_henselRootPSFrom d fA B m0 h0 h1
    apply ModSerN.ext; funext i
    have hc := coeff_divXPowPS 1 (henselRootPSFrom d fA B m0 h0 h1) hlt i.1
    change PadicInt.toZModPow 5 (PowerSeries.coeff i.1 (divXPowPS 1 _ hlt)) = _
    rw [hc]; fin_cases i <;> rw [← hs5] <;> rfl
  have hev49 : mod5To49 (PadicInt.toZModPow 5 (evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde d fA B m0 h0 h1))) =
      mod5To49 s5.c1 + 7 * mod5To49 s5.c2 * mod5To49 (PadicInt.toZModPow 5 mm) := by
    simpa using mod5To49_evalPS_seven_mul_N (by omega : 2 ≤ 4) htilde mm
  have hm0_49 : mod5To49 (PadicInt.toZModPow 5 m0) = (m4 : ZMod (7 ^ 2)) := by
    rw [← mod4To49_mod5To4, mod5To4_toZModPow5, hm4, map_natCast]
  rw [map_add, map_mul, map_add, map_mul, hm0_49, hev49]; unfold henselM49; ring

def modSerN_c0Hom {N : ℕ} (hN : 0 < N) : ModSerN N →+* ZMod (7 ^ 5) where
  toFun s := s.coeff ⟨0, hN⟩
  map_one' := by simp [ModSerN.one_coeff]
  map_mul' a b := by simp [ModSerN.mul_coeff]
  map_zero' := rfl
  map_add' _ _ := rfl

lemma det3_fast {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    A.det = A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
            A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
            A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by
  rw [Matrix.det_fin_three]; ring

lemma adj4_fast {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    A.adjugate i j =
      let B := A.submatrix j.succAbove i.succAbove
      let d := B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) -
               B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) +
               B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0)
      if ((j : ℕ) + (i : ℕ)) % 2 = 0 then d else -d := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ j]
  simp only [Matrix.updateRow_self, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.submatrix_updateRow_succAbove]
  rw [det3_fast]
  rcases Nat.even_or_odd ((j : ℕ) + (i : ℕ)) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, show (k + k) % 2 = 0 by omega, show k + k = 2 * k by omega, pow_mul]; simp
  · rw [hk, show (2 * k + 1) % 2 = 1 by omega, pow_add, pow_mul]; simp

lemma quotMulWPow_quotOne {d : ℕ} {R : Type*} [CommRing R] (p : Fin d → R) :
    ∀ (k : ℕ), k < d → quotMulWPow p k quotOne = fun i : Fin d => if i.1 = k then 1 else 0
  | 0, _ => by funext i; simp [quotMulWPow, quotOne, quotConst]
  | k + 1, hd => by
    have ih := quotMulWPow_quotOne p k (Nat.lt_of_succ_lt hd)
    funext i; change quotMulW p (quotMulWPow p k quotOne) i = _
    rw [ih]; unfold quotMulW
    have hd0 : 0 < d := by omega
    have hdk : d - 1 ≠ k := by omega
    simp only [hd0, ↓reduceDIte, hdk, ↓reduceIte, zero_mul, sub_zero]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceDIte, show (0 : ℕ) ≠ k + 1 by omega, ↓reduceIte]
    · simp only [hi0, ↓reduceDIte, show (i.1 - 1 = k) ↔ (i.1 = k + 1) by omega]

lemma quotMul_quotOne {d : ℕ} {R : Type*} [CommRing R] (p f : Fin d → R) :
    quotMul p f quotOne = f := by
  funext i; unfold quotMul
  trans ∑ k : Fin d, f k * (if i.1 = k.1 then (1 : R) else 0)
  · refine Finset.sum_congr rfl fun k _ => ?_; rw [quotMulWPow_quotOne p k.1 k.2]
  · simp [← Fin.ext_iff]

lemma quotOne_quotMul {d : ℕ} {R : Type*} [CommRing R] (hd : 0 < d) (p f : Fin d → R) :
    quotMul p quotOne f = f := by
  funext i; unfold quotMul
  trans ∑ k : Fin d, (if k = ⟨0, hd⟩ then (1 : R) else 0) * quotMulWPow p k.1 f i
  · refine Finset.sum_congr rfl fun k _ => ?_; simp [quotOne, quotConst, Fin.ext_iff]
  · simp [quotMulWPow]

lemma divHom_eq_of_eq {d : ℕ} {u v : Stage2.V d ℚ_[7]} (h : u = v) (hu : u ≠ 0) (hv : v ≠ 0) :
    Stage2.divHom d u hu = Stage2.divHom d v hv := by
  subst h; rfl

lemma quotPow_zero_occ {d : ℕ} {R : Type*} [CommRing R] (p f : Fin d → R) :
    quotPow p f 0 = quotOne := rfl

lemma quotPow_one_occ {d : ℕ} {R : Type*} [CommRing R] (p f : Fin d → R) :
    quotPow p f 1 = f := quotMul_quotOne p f

lemma quotPow_two_occ {d : ℕ} {R : Type*} [CommRing R] (p f : Fin d → R) :
    quotPow p f 2 = quotMul p f f := by change quotMul p f (quotPow p f 1) = _; rw [quotPow_one_occ]

lemma quotPow_three_occ {d : ℕ} {R : Type*} [CommRing R] (p f : Fin d → R) :
    quotPow p f 3 = quotMul p f (quotPow p f 2) := rfl

lemma reducedMon3_cases (m : Stage2.ReducedMon 3) :
    m.1 = (3, 0, 0) ∨ m.1 = (2, 1, 0) ∨ m.1 = (2, 0, 1) ∨ m.1 = (1, 2, 0) ∨ m.1 = (1, 1, 1) ∨
    m.1 = (1, 0, 2) ∨ m.1 = (0, 3, 0) ∨ m.1 = (0, 2, 1) ∨ m.1 = (0, 1, 2) ∨ m.1 = (0, 0, 3) := by
  revert m; decide

lemma h7LocQ7_zero_right (D : Stage2.Div0 ℚ_[7]) : h7LocQ7 D 0 = 0 := by
  rw [h7LocQ7_symm, h7LocQ7_zero_left]


lemma eq_zero_of_evalPS_seven_mul_eq_zero (f : PowerSeries ℤ_[7]) (m0 : ℤ_[7])
    (hc0 : PowerSeries.constantCoeff f = 0)
    (hc1 : PadicInt.toZMod (PowerSeries.coeff 1 f) ≠ 0)
    (hm0 : evalPS (7 * m0) (dvd_mul_right 7 m0) f = 0) : m0 = 0 := by
  have hlt : ∀ j < 1, PowerSeries.coeff j f = 0 := fun j hj => by
    obtain rfl : j = 0 := by omega
    rwa [PowerSeries.coeff_zero_eq_constantCoeff]
  have hfac := evalPS_divXPowPS 1 f hlt (dvd_mul_right 7 m0)
  rw [pow_one, hm0] at hfac
  have hg_u : PadicInt.toZMod (PowerSeries.constantCoeff (divXPowPS 1 f hlt)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hc1
  have hg_ne : evalPS (7 * m0) (dvd_mul_right 7 m0) (divXPowPS 1 f hlt) ≠ 0 := fun h0 =>
    hg_u (by rw [← toZMod_evalPS (dvd_mul_right 7 m0), h0, map_zero])
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac.symm).resolve_right hg_ne)).resolve_left (by norm_num)

lemma mod5To343_log7_unit_div_N3 {p q : PowerSeries ℤ_[7]} {p3 q3 : ModSerN 3}
    (hp : PadicInt.toZMod (PowerSeries.constantCoeff p) ≠ 0)
    (hq : PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0)
    (hp3 : toModSerN 3 p = p3) (hq3 : toModSerN 3 q = q3) (m : ℤ_[7]) :
    let y := mod5To343 (PadicInt.toZModPow 5 m)
    mod5To343 (PadicInt.toZModPow 5 (log7 ((evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) /
      (evalPS (7 * m) (dvd_mul_right 7 m) q : ℚ_[7])))) =
    log7Mod343 ((mod5To343 (p3.coeff 0) + 7 * mod5To343 (p3.coeff 1) * y + 49 * mod5To343 (p3.coeff 2) * y ^ 2) *
      (mod5To343 (q3.coeff 0) + 7 * mod5To343 (q3.coeff 1) * y + 49 * mod5To343 (q3.coeff 2) * y ^ 2)⁻¹) := by
  have hu := toZModPow5_div_unit_ne hp hq m
  rw [mod5To343_log7_div_Z7 _ _ hu.1 hu.2, mod5To343_evalPS_seven_mul_N (by omega) hp3 m,
    mod5To343_evalPS_seven_mul_N (by omega) hq3 m]; rfl

lemma mod5To343_hensel_root (d : ℕ) (B : Disk11) (fA : Stage2.V d (PowerSeries ℤ_[7])) (m0 : ℤ_[7])
    (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0) (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff fA) B) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff fA) B))) ≠ 0)
    (m4 : ℕ) (s5 : ModSer5) (hm4 : PadicInt.toZModPow 4 m0 = (m4 : ZMod (7 ^ 4)))
    (hs5 : toModSer5 (henselRootPSFrom d fA B m0 h0 h1) = s5) (mm : ℤ_[7]) :
    mod5To343 (PadicInt.toZModPow 5 (m0 + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde d fA B m0 h0 h1))) =
      henselM343 m4 s5 (mod5To343 (PadicInt.toZModPow 5 mm)) := by
  have htilde : toModSerN 4 (henselRootPSFromTilde d fA B m0 h0 h1) = ⟨![s5.c1, s5.c2, s5.c3, s5.c4]⟩ := by
    have hlt : ∀ j < 1, PowerSeries.coeff j (henselRootPSFrom d fA B m0 h0 h1) = 0 := fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact constantCoeff_henselRootPSFrom d fA B m0 h0 h1
    apply ModSerN.ext; funext i
    have hc := coeff_divXPowPS 1 (henselRootPSFrom d fA B m0 h0 h1) hlt i.1
    change PadicInt.toZModPow 5 (PowerSeries.coeff i.1 (divXPowPS 1 _ hlt)) = _
    rw [hc]; fin_cases i <;> rw [← hs5] <;> rfl
  have hev343 : mod5To343 (PadicInt.toZModPow 5 (evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde d fA B m0 h0 h1))) =
      mod5To343 s5.c1 + 7 * mod5To343 s5.c2 * mod5To343 (PadicInt.toZModPow 5 mm) +
      49 * mod5To343 s5.c3 * (mod5To343 (PadicInt.toZModPow 5 mm)) ^ 2 := by
    simpa using mod5To343_evalPS_seven_mul_N (by omega : 3 ≤ 4) htilde mm
  have hm0_343 : mod5To343 (PadicInt.toZModPow 5 m0) = (m4 : ZMod (7 ^ 3)) := by
    rw [← mod4To343_mod5To4, mod5To4_toZModPow5, hm4, map_natCast]
  simp only [map_add, map_mul, hm0_343, hev343]; unfold henselM343; ring

end BdmtvSplitCartan13.Stage4

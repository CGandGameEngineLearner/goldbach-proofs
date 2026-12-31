import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocal

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination: Exact Vacant-Disk Relations & `aCoordsQ7` mod `7^4`

Establishes exact divisor relations over `ℚ_[7]` linking all four vacant residue disks
`V0, V1, V2, V3` to the 7 rational points `P0..P6` and tiny-disk shifts:
1. `aCoordsQ7 : Stage2.Pic0 ℚ_[7] →+ (Fin 3 → ℤ_[7])` extending `aCoords` to `Pic0 ℚ_[7]`,
   with exact values on `P0..P6` and mod-`7^4` tiny-disk readout.
2. `vacant_V1_relation`: exact degree-1 line ratio `Y / Z` proving
   `divFuncRaw (Y / Z) = ([V1(0)] - [P0]) + ([V0(0)] - [P0]) + ([P3] - [P0]) - ([P1] - [P0]) - ([P2] - [P0])`
   and `aCoordsQ7 (jEmb V1) = ![3, 2, -3] - aCoordsQ7 (jEmb V0)`.
3. `mulSpec33` + generic certified cubic-ratio lifter `vacant_cubic_relation`, applied in
   acyclic order `V2 → V0 → V1 → V3` to prove exact mod-`7^4` coordinates:
   - `aCoordsQ7 (jEmb V2) ≡ ![1707, 747, 1729] (mod 7^4)`
   - `aCoordsQ7 (jEmb V0) ≡ ![2369, 648, 2013] (mod 7^4)`
   - `aCoordsQ7 (jEmb V1) ≡ ![35, 1755, 385] (mod 7^4)`
   - `aCoordsQ7 (jEmb V3) ≡ ![240, 6, 289] (mod 7^4)`
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical Matrix

/-! ## Section 1: `aCoordsQ7`, Occupied-Disk Coordinates, and Tiny-Disk Readout mod `7^4` -/

private lemma seven_ne_zero_Z7 : (7 : ℤ_[7]) ≠ 0 := fun h => by
  have := congrArg (algebraMap ℤ_[7] ℚ_[7]) h; norm_num at this

/-- Exact 7-adic Mordell–Weil coordinate homomorphism on `Pic0 ℚ_[7]`, extending `aCoords`. -/
noncomputable def aCoordsQ7 : Stage2.Pic0 ℚ_[7] →+ (Fin 3 → ℤ_[7]) where
  toFun x := (fun i => divSeven (seven_dvd_log7Pic0Q7 x i)) ᵥ* trueLog7BasisMatDiv7Inv
  map_zero' := by
    have h0 : (fun i => divSeven (seven_dvd_log7Pic0Q7 0 i)) = 0 := by
      funext i; simp only [Pi.zero_apply]
      have hz : log7Pic0Q7 0 i = 0 := by rw [map_zero]; rfl
      have h1 : (7 : ℤ_[7]) * divSeven (seven_dvd_log7Pic0Q7 0 i) = 0 := by
        rw [seven_mul_divSeven, hz]
      exact (mul_eq_zero.mp h1).resolve_left seven_ne_zero_Z7
    rw [h0, Matrix.zero_vecMul]
  map_add' x y := by
    have hadd : (fun i => divSeven (seven_dvd_log7Pic0Q7 (x + y) i)) =
        (fun i => divSeven (seven_dvd_log7Pic0Q7 x i)) + (fun i => divSeven (seven_dvd_log7Pic0Q7 y i)) := by
      funext i; simp only [Pi.add_apply]
      have h1 : (7 : ℤ_[7]) * divSeven (seven_dvd_log7Pic0Q7 (x + y) i) =
          (7 : ℤ_[7]) * (divSeven (seven_dvd_log7Pic0Q7 x i) + divSeven (seven_dvd_log7Pic0Q7 y i)) := by
        rw [seven_mul_divSeven, map_add, Pi.add_apply, mul_add, seven_mul_divSeven, seven_mul_divSeven]
      exact mul_left_cancel₀ seven_ne_zero_Z7 h1
    rw [hadd, Matrix.add_vecMul]

theorem aCoordsQ7_mapPic0 (x : Stage2.Pic0 ℚ) :
    aCoordsQ7 (Stage2.mapPic0 (algebraMap ℚ ℚ_[7]) x) = aCoords x := by
  rfl

/-- Explicit mod-`7^4` inverse matrix `(trueLog7BasisMat / 7)⁻¹ mod 7^4`. -/
def log7BasisMatDiv7Inv4 : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 4)) :=
  !![992, 407, 1209; 407, 785, 1787; 802, 1002, 190]

theorem toZModPow4_trueLog7BasisMatDiv7Inv_eq :
    (PadicInt.toZModPow 4).mapMatrix trueLog7BasisMatDiv7Inv = log7BasisMatDiv7Inv4 := by
  set A := (PadicInt.toZModPow 4).mapMatrix trueLog7BasisMatDiv7
  set B := (PadicInt.toZModPow 4).mapMatrix trueLog7BasisMatDiv7Inv
  have hAB : A * B = 1 := by
    have h := congrArg ((PadicInt.toZModPow 4).mapMatrix) trueLog7BasisMatDiv7_mul_inv
    simpa only [map_mul, map_one] using h
  have hLA : log7BasisMatDiv7Inv4 * A = 1 := by
    dsimp only [A]
    rw [toZModPow4_trueLog7BasisMatDiv7, toZModPow4_log7BasisMatDiv7]
    decide +kernel
  calc B = 1 * B := (Matrix.one_mul B).symm
    _ = (log7BasisMatDiv7Inv4 * A) * B := by rw [hLA]
    _ = log7BasisMatDiv7Inv4 * (A * B) := Matrix.mul_assoc _ _ _
    _ = log7BasisMatDiv7Inv4 := by rw [hAB, Matrix.mul_one]

/-- Exact quotient `intPS f m / 7 mod 7^4` from `toModSer5 f` and `m mod 7^4`. -/
def divSevenIntModSer4 (s : ModSer5) (m : ZMod (7 ^ 4)) : ZMod (7 ^ 4) :=
  let c := ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4))
  c s.c0 * m + 1204 * c s.c1 * m ^ 2 + 1617 * c s.c2 * m ^ 3 + 686 * c s.c3 * m ^ 4

theorem toZModPow4_divSeven_intPS (f : PowerSeries ℤ_[7]) (m : ℤ_[7]) (h7 : (7 : ℤ_[7]) ∣ intPS f m) :
    PadicInt.toZModPow 4 (divSeven h7) = divSevenIntModSer4 (toModSer5 f) (PadicInt.toZModPow 4 m) := by
  set q := divSeven h7
  set r := divSevenIntModSer4 (toModSer5 f) (PadicInt.toZModPow 4 m)
  have hcast : ∀ x : ℤ_[7], ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4)) (PadicInt.toZModPow 5 x) =
      PadicInt.toZModPow 4 x := fun x =>
    congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 7) 4 5 (by omega))) x
  have h7eq : ∀ a b : ZMod (7 ^ 5),
      ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4)) a =
      ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4)) b →
      (7 : ZMod (7 ^ 5)) * a = (7 : ZMod (7 ^ 5)) * b := fun a b hab => by
    have hz : ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4)) (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hd : (7 ^ 4 : ℕ) ∣ (a - b).val := by
      rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4))),
        ZMod.natCast_zmod_val]; exact hz
    rcases hd with ⟨k, hk⟩
    have h0 : (7 : ZMod (7 ^ 5)) * (a - b) = 0 := by
      rw [← ZMod.natCast_zmod_val (a - b), hk, Nat.cast_mul, ← mul_assoc,
        show (7 : ZMod (7 ^ 5)) * ((7 ^ 4 : ℕ) : ZMod (7 ^ 5)) = 0 by decide, zero_mul]
    rw [mul_sub] at h0; exact sub_eq_zero.mp h0
  have h5q : (7 : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 q = PadicInt.toZModPow 5 (intPS f m) := by
    rw [← map_ofNat (PadicInt.toZModPow 5) 7, ← map_mul, seven_mul_divSeven]
  have h5r : (7 : ZMod (7 ^ 5)) * (r.val : ZMod (7 ^ 5)) = PadicInt.toZModPow 5 (intPS f m) := by
    rw [toZModPow5_intPS]
    set t : ZMod (7 ^ 5) :=
      (toModSer5 f).c0 * PadicInt.toZModPow 5 m +
      1204 * (toModSer5 f).c1 * (PadicInt.toZModPow 5 m) ^ 2 +
      1617 * (toModSer5 f).c2 * (PadicInt.toZModPow 5 m) ^ 3 +
      686 * (toModSer5 f).c3 * (PadicInt.toZModPow 5 m) ^ 4
    have ht : (7 : ZMod (7 ^ 5)) * t =
        7 * (toModSer5 f).c0 * PadicInt.toZModPow 5 m +
        8428 * (toModSer5 f).c1 * (PadicInt.toZModPow 5 m) ^ 2 +
        11319 * (toModSer5 f).c2 * (PadicInt.toZModPow 5 m) ^ 3 +
        4802 * (toModSer5 f).c3 * (PadicInt.toZModPow 5 m) ^ 4 := by dsimp only [t]; ring
    change _ = 7 * (toModSer5 f).c0 * PadicInt.toZModPow 5 m +
      8428 * (toModSer5 f).c1 * (PadicInt.toZModPow 5 m) ^ 2 +
      11319 * (toModSer5 f).c2 * (PadicInt.toZModPow 5 m) ^ 3 +
      4802 * (toModSer5 f).c3 * (PadicInt.toZModPow 5 m) ^ 4
    rw [← ht]; apply h7eq
    simp only [map_natCast, ZMod.natCast_zmod_val, t, map_add, map_mul, map_pow, map_ofNat, hcast, r,
      divSevenIntModSer4]
  have hdiff : (7 : ZMod (7 ^ 5)) * ((PadicInt.toZModPow 4 q - r).val : ZMod (7 ^ 5)) = 0 := by
    have h1 : (7 : ZMod (7 ^ 5)) * (PadicInt.toZModPow 5 q - (r.val : ZMod (7 ^ 5))) = 0 := by
      rw [mul_sub, h5q, h5r, sub_self]
    rw [← h1]; apply h7eq
    simp only [map_natCast, ZMod.natCast_zmod_val, map_sub, hcast]
  rw [show (7 : ZMod (7 ^ 5)) = ((7 : ℕ) : ZMod (7 ^ 5)) from rfl, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hdiff
  have hd : 7 ^ 4 ∣ (PadicInt.toZModPow 4 q - r).val :=
    (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 7)).mp (by simpa [pow_succ'] using hdiff)
  have hz : PadicInt.toZModPow 4 q - r = 0 := by
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow 4 q - r), ZMod.natCast_eq_zero_iff]; exact hd
  exact sub_eq_zero.mp hz

/-- Computable mod-`7^4` formula for `aCoordsQ7 (jEmb P(Q, m) - jEmb P(Q, 0))`. -/
def aCoordsTiny4 (Q : Disk11) (cm : ZMod (7 ^ 4)) : Fin 3 → ZMod (7 ^ 4) :=
  (fun i => divSevenIntModSer4 (diskOmega5 Q i) cm) ᵥ* log7BasisMatDiv7Inv4

theorem toZModPow4_aCoordsQ7_tiny (Q : Disk11) (m : ℤ_[7]) (j : Fin 3) :
    PadicInt.toZModPow 4 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q m) - Stage2.jEmb (diskParamPt Q 0)) j) =
      aCoordsTiny4 Q (PadicInt.toZModPow 4 m) j := by
  change PadicInt.toZModPow 4
      (((fun i => divSeven (seven_dvd_log7Pic0Q7 (Stage2.jEmb (diskParamPt Q m) - Stage2.jEmb (diskParamPt Q 0)) i)) ᵥ*
        trueLog7BasisMatDiv7Inv) j) = _
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, aCoordsTiny4]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlog : log7Pic0Q7 (Stage2.jEmb (diskParamPt Q m) - Stage2.jEmb (diskParamPt Q 0)) i =
      intPS ((diskSpec Q).omegaPullPS i) m := by
    rw [log7Pic0Q7_tiny, intOmega, intOmega, intPS_zero, sub_zero]
  have hdiv : divSeven (seven_dvd_log7Pic0Q7 (Stage2.jEmb (diskParamPt Q m) - Stage2.jEmb (diskParamPt Q 0)) i) =
      divSeven (seven_dvd_intOmega Q i m) := by
    apply mul_left_cancel₀ seven_ne_zero_Z7
    rw [seven_mul_divSeven, seven_mul_divSeven, hlog]; rfl
  congr 1
  · refine (congrArg (PadicInt.toZModPow 4) hdiv).trans ?_
    exact (toZModPow4_divSeven_intPS ((diskSpec Q).omegaPullPS i) m (seven_dvd_intOmega Q i m)).trans
      (by rw [toModSer5_omegaPullPS])
  · exact congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 4)) => M i j) toZModPow4_trueLog7BasisMatDiv7Inv_eq

private lemma diskParamPt_zero_eq_mkPt (Q : Disk11) {x y z : ℚ_[7]}
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0)
    (c : ℚ_[7]) (hc : c ≠ 0)
    (hx : ((diskSpec Q).x0 : ℚ_[7]) = c * x)
    (hy : ((diskSpec Q).y0 : ℚ_[7]) = c * y)
    (hz : ((diskSpec Q).z0 : ℚ_[7]) = c * z) :
    diskParamPt Q 0 = Stage2.mkPt x y z hne hQ := by
  have hev0 : ∀ f : PowerSeries ℤ_[7],
      evalPS (7 * (0 : ℤ_[7])) (dvd_mul_right 7 0) f = PowerSeries.coeff 0 f := fun f => by
    change evalPSFun (7 * 0) f = _; rw [mul_zero, evalPSFun_zero_arg, PowerSeries.coeff_zero_eq_constantCoeff]
  unfold diskParamPt; rw [Stage2.mkPt_eq_iff]
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · change ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec Q).xPS : ℤ_[7]) : ℚ_[7]) = c * x
    rw [hev0, (diskSpec Q).coeff0_coords.1]; exact hx
  · change ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec Q).yPS : ℤ_[7]) : ℚ_[7]) = c * y
    rw [hev0, (diskSpec Q).coeff0_coords.2.1]; exact hy
  · change ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec Q).zPS : ℤ_[7]) : ℚ_[7]) = c * z
    rw [hev0, (diskSpec Q).coeff0_coords.2.2]; exact hz

theorem diskParamPt_P0_zero : diskParamPt .P0 0 = Stage2.P0_pt ℚ_[7] :=
  diskParamPt_zero_eq_mkPt .P0 _ _ 1 one_ne_zero (by simp [diskSpec]) (by simp [diskSpec]) (by simp [diskSpec])

theorem diskParamPt_P1_zero : diskParamPt .P1 0 = Stage2.P1_pt ℚ_[7] :=
  diskParamPt_zero_eq_mkPt .P1 _ _ 1 one_ne_zero (by simp [diskSpec]) (by simp [diskSpec]) (by simp [diskSpec])

theorem diskParamPt_P2_zero : diskParamPt .P2 0 = Stage2.P2_pt ℚ_[7] :=
  diskParamPt_zero_eq_mkPt .P2 _ _ 1 one_ne_zero (by simp [diskSpec]) (by simp [diskSpec]) (by simp [diskSpec])

theorem diskParamPt_P3_zero : diskParamPt .P3 0 = Stage2.P3_pt ℚ_[7] :=
  diskParamPt_zero_eq_mkPt .P3 _ _ 1 one_ne_zero (by simp [diskSpec]) (by simp [diskSpec]) (by simp [diskSpec])

theorem diskParamPt_P4_zero : diskParamPt .P4 0 = Stage2.P4_pt ℚ_[7] :=
  diskParamPt_zero_eq_mkPt .P4 _ _ 1 one_ne_zero (by simp [diskSpec]) (by simp [diskSpec]) (by simp [diskSpec])

theorem diskParamPt_P5_zero : diskParamPt .P5 0 = Stage2.P5_pt ℚ_[7] :=
  diskParamPt_zero_eq_mkPt .P5 _ _ 1 one_ne_zero (by simp [diskSpec]) (by simp [diskSpec]) (by simp [diskSpec])

theorem diskParamPt_P6_zero : diskParamPt .P6 0 = Stage2.P6_pt ℚ_[7] := by
  have h5 : (inv5Z7 : ℚ_[7]) * 5 = 1 := by
    have h := congrArg (algebraMap ℤ_[7] ℚ_[7]) five_mul_inv5Z7
    simp only [map_mul, map_ofNat, map_one] at h
    change (5 : ℚ_[7]) * (inv5Z7 : ℚ_[7]) = 1 at h
    linear_combination h
  have hinv_ne : (inv5Z7 : ℚ_[7]) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h5; exact zero_ne_one h5
  refine diskParamPt_zero_eq_mkPt .P6 _ _ (inv5Z7 : ℚ_[7]) hinv_ne ?_ ?_ ?_
  · simp only [diskSpec, PadicInt.coe_one]; exact h5.symm
  · change algebraMap ℤ_[7] ℚ_[7] (3 * inv5Z7) = (inv5Z7 : ℚ_[7]) * 3
    rw [map_mul, map_ofNat]; exact mul_comm _ _
  · change algebraMap ℤ_[7] ℚ_[7] (2 * inv5Z7) = (inv5Z7 : ℚ_[7]) * 2
    rw [map_mul, map_ofNat]; exact mul_comm _ _

theorem aCoordsQ7_P0 : aCoordsQ7 (Stage2.jEmb (diskParamPt .P0 0)) = ![0, 0, 0] := by
  rw [diskParamPt_P0_zero, Stage2.jEmb_P0, map_zero]; ext i; fin_cases i <;> rfl

theorem aCoordsQ7_P1 : aCoordsQ7 (Stage2.jEmb (diskParamPt .P1 0)) = ![1, 0, 0] := by
  rw [diskParamPt_P1_zero, ← Stage2.mapPt_P1 (algebraMap ℚ ℚ_[7]), ← Stage2.mapPic0_jEmb, aCoordsQ7_mapPic0]
  exact aCoords_D1

theorem aCoordsQ7_P2 : aCoordsQ7 (Stage2.jEmb (diskParamPt .P2 0)) = ![0, 1, 0] := by
  rw [diskParamPt_P2_zero, ← Stage2.mapPt_P2 (algebraMap ℚ ℚ_[7]), ← Stage2.mapPic0_jEmb, aCoordsQ7_mapPic0]
  exact aCoords_D2

theorem aCoordsQ7_P4 : aCoordsQ7 (Stage2.jEmb (diskParamPt .P4 0)) = ![0, 0, 1] := by
  rw [diskParamPt_P4_zero, ← Stage2.mapPt_P4 (algebraMap ℚ ℚ_[7]), ← Stage2.mapPic0_jEmb, aCoordsQ7_mapPic0]
  exact aCoords_D4

theorem aCoordsQ7_P3 : aCoordsQ7 (Stage2.jEmb (diskParamPt .P3 0)) = ![-2, -1, 3] := by
  rw [diskParamPt_P3_zero, ← Stage2.mapPt_P3 (algebraMap ℚ ℚ_[7]), ← Stage2.mapPic0_jEmb, aCoordsQ7_mapPic0]
  change aCoords (Stage2.D3_pic0 ℚ) = _
  rw [Stage2.D3_pic0_eq, map_add, map_sub, map_zsmul, map_zsmul, aCoords_D1, aCoords_D2, aCoords_D4]
  ext i; fin_cases i <;> norm_num

theorem aCoordsQ7_P5 : aCoordsQ7 (Stage2.jEmb (diskParamPt .P5 0)) = ![2, 2, -4] := by
  rw [diskParamPt_P5_zero, ← Stage2.mapPt_P5 (algebraMap ℚ ℚ_[7]), ← Stage2.mapPic0_jEmb, aCoordsQ7_mapPic0]
  change aCoords (Stage2.D5_pic0 ℚ) = _
  rw [Stage2.D5_pic0_eq, map_sub, map_add, map_zsmul, map_zsmul, map_zsmul, aCoords_D1, aCoords_D2, aCoords_D4]
  ext i; fin_cases i <;> norm_num

theorem aCoordsQ7_P6 : aCoordsQ7 (Stage2.jEmb (diskParamPt .P6 0)) = ![3, 0, -3] := by
  rw [diskParamPt_P6_zero, ← Stage2.mapPt_P6 (algebraMap ℚ ℚ_[7]), ← Stage2.mapPic0_jEmb, aCoordsQ7_mapPic0]
  change aCoords (Stage2.D6_pic0 ℚ) = _
  rw [Stage2.D6_pic0_eq, map_sub, map_zsmul, map_zsmul, aCoords_D1, aCoords_D4]
  ext i; fin_cases i <;> norm_num

/-! ## Section 2: Exact Degree-1 Line Relation `Y / Z` for `V1` -/

/-- The line `Y` in `Stage2.V 1 R`. -/
def Y_V1 (R : Type*) [CommRing R] : Stage2.V 1 R :=
  Stage2.monToV 1 0 1 0

theorem Y_V1_Q7_ne_zero : Y_V1 ℚ_[7] ≠ 0 := by
  intro h
  have hQ : qfPoly (0 : ℚ_[7]) 1 0 = 0 := by simp [qfPoly]
  have hev := Stage2.evalV_monToV (R := ℚ_[7]) (by decide : 0 + 1 + 0 = 1) 0 1 0 hQ
  change Stage2.evalV 1 (Y_V1 ℚ_[7]) 0 1 0 = _ at hev
  rw [h, Stage2.evalV_zero] at hev; norm_num at hev

private lemma divHom_Y_V1_eq :
    Stage2.divHom 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) (1 : ℤ) +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V0 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V1 0)) 1 := by
  have hev0 : ∀ Q : Disk11, (diskSpec Q).y0 = 0 →
      1 ≤ Stage2.divHom 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero (Stage2.ptPlace (diskParamPt Q 0)) := fun Q hy0 => by
    have hpos : 0 < Stage2.divHom 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero (Stage2.ptPlace (diskParamPt Q 0)) := by
      rw [diskParamPt, Stage2.divHom_ptPlace_pos_iff]
      have h1 := Stage2.evalV_monToV (R := ℚ_[7]) (by decide : 0 + 1 + 0 = 1)
        ((diskParam Q 0).1 : ℚ_[7]) ((diskParam Q 0).2.1 : ℚ_[7]) ((diskParam Q 0).2.2 : ℚ_[7])
        (diskParam_coe_qfPoly Q 0)
      change Stage2.evalV 1 (Y_V1 ℚ_[7]) _ _ _ = _ at h1; rw [h1]
      have hy : (diskParam Q 0).2.1 = 0 := by
        change evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec Q).yPS = 0
        change evalPSFun (7 * 0) (diskSpec Q).yPS = 0
        rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.1, hy0]
      simp [hy]
    omega
  set S : Finset Disk11 := {.P0, .P3, .V0, .V1}
  set E : Stage2.Div ℚ_[7] := ∑ Q ∈ S, Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (1 : ℤ)
  have hE_eq : E = Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V0 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .V1 0)) 1 := by
    dsimp only [E, S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; abel
  have hle : E ≤ Stage2.divHom 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero := by
    intro v
    have hsum : E v = ∑ Q ∈ S, (Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) (1 : ℤ)) v := by
      dsimp only [E]; clear hE_eq
      induction S using Finset.cons_induction with | empty => simp | cons a s ha _ => simp
    rw [hsum]
    by_cases hv : ∃ Q ∈ S, v = Stage2.ptPlace (diskParamPt Q 0)
    · rcases hv with ⟨Q, hQS, rfl⟩
      rw [Finset.sum_eq_single Q]
      · rw [Finsupp.single_eq_same]
        have hy0 : (diskSpec Q).y0 = 0 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQS
          rcases hQS with rfl | rfl | rfl | rfl <;> rfl
        exact hev0 Q hy0
      · intro Q' _ hne
        exact Finsupp.single_eq_of_ne (fun h => hne (ptPlace_diskParamPt_inj h).1.symm)
      · intro h; exact absurd hQS h
    · push Not at hv
      rw [Finset.sum_eq_zero fun Q hQ => Finsupp.single_eq_of_ne (hv Q hQ)]
      exact Stage2.divHom_nonneg 1 _ _ v
  have hdiff_nn : 0 ≤ Stage2.divHom 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero - E := sub_nonneg.mpr hle
  have hdegE : Stage2.degDiv E = 4 := by
    rw [hE_eq]; simp [Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
  have hdeg0 : Stage2.degDiv (Stage2.divHom 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero - E) = 0 := by
    rw [map_sub, Stage2.degDiv_divHom, hdegE]; norm_num
  have hdiff0 : Stage2.divHom 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero - E = 0 :=
    (Stage2.eq_of_le_of_degDiv_eq hdiff_nn (by rw [map_zero, hdeg0])).symm
  rw [← hE_eq]; exact sub_eq_zero.mp hdiff0

/-- **Exact `V1` Line Relation (`Y / Z`)**:
`divFuncRaw (Y / Z) = ([V1(0)] - [P0]) + ([V0(0)] - [P0]) + ([P3] - [P0]) - ([P1] - [P0]) - ([P2] - [P0])`. -/
theorem vacant_V1_relation :
    Stage2.divFuncRaw
      (Stage2.toFuncFieldUnit 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero /
       Stage2.toFuncFieldUnit 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero) =
      (Finsupp.single (Stage2.ptPlace (diskParamPt .V1 0)) (1 : ℤ) - Finsupp.single (Stage2.Place.inf .P0) 1) +
      (Finsupp.single (Stage2.ptPlace (diskParamPt .V0 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) +
      (Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) -
      (Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) -
      (Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) := by
  have hsub : Stage2.divFuncRaw
      (Stage2.toFuncFieldUnit 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero /
       Stage2.toFuncFieldUnit 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero) =
      Stage2.divHom 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero - Stage2.divHom 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero := by
    ext v; simp [Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div]
  have hHZ : Stage2.H_Z ℚ_[7] =
      2 • Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ) +
      Finsupp.single (Stage2.Place.inf .P1) 1 + Finsupp.single (Stage2.Place.inf .P2) 1 := by
    ext v; cases v with
    | inl w => simp [Stage2.H_Z_apply_fin]
    | inr p =>
      cases p <;>
        simp [Stage2.H_Z_apply_P0, Stage2.H_Z_apply_P1, Stage2.H_Z_apply_P2]
  have hP0 : Stage2.ptPlace (diskParamPt .P0 0) = Stage2.Place.inf .P0 := ptPlace_diskParamPt_inf .P0
  have hP1 : Stage2.ptPlace (diskParamPt .P1 0) = Stage2.Place.inf .P1 := ptPlace_diskParamPt_inf .P1
  have hP2 : Stage2.ptPlace (diskParamPt .P2 0) = Stage2.Place.inf .P2 := ptPlace_diskParamPt_inf .P2
  rw [hsub, divHom_Y_V1_eq, divHom_Z_V1, hHZ, hP0, hP1, hP2, two_smul]; abel

/-- Exact coordinate relation `aCoordsQ7 (jEmb V1) = ![3, 2, -3] - aCoordsQ7 (jEmb V0)` in `ℤ_[7]`. -/
theorem aCoordsQ7_V1_eq :
    aCoordsQ7 (Stage2.jEmb (diskParamPt .V1 0)) =
      ![3, 2, -3] - aCoordsQ7 (Stage2.jEmb (diskParamPt .V0 0)) := by
  let u := Stage2.toFuncFieldUnit 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero /
           Stage2.toFuncFieldUnit 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero
  have hpic0 : Stage2.jEmb (diskParamPt .V1 0) + Stage2.jEmb (diskParamPt .V0 0) +
      Stage2.jEmb (diskParamPt .P3 0) - Stage2.jEmb (diskParamPt .P1 0) - Stage2.jEmb (diskParamPt .P2 0) = 0 := by
    have hmk : Stage2.jEmb (diskParamPt .V1 0) + Stage2.jEmb (diskParamPt .V0 0) +
        Stage2.jEmb (diskParamPt .P3 0) - Stage2.jEmb (diskParamPt .P1 0) - Stage2.jEmb (diskParamPt .P2 0) =
        Stage2.mkPic0 (Stage2.divFuncRaw u) (Stage2.degDiv_divFuncRaw u) := by
      unfold Stage2.jEmb
      rw [← Stage2.mkPic0_add, ← Stage2.mkPic0_add, ← Stage2.mkPic0_sub, ← Stage2.mkPic0_sub]
      exact mkPic0_congr vacant_V1_relation.symm _ _
    rw [hmk, Stage2.mkPic0_eq_zero_iff]; exact ⟨u, rfl⟩
  have ha := congrArg aCoordsQ7 hpic0
  rw [map_sub, map_sub, map_add, map_add, map_zero, aCoordsQ7_P3, aCoordsQ7_P1, aCoordsQ7_P2] at ha
  funext i
  have hi := congrFun ha i
  fin_cases i <;> (dsimp at hi ⊢; linear_combination hi)

/-! ## Section 3: `mulSpec33` & Generic Certified Cubic-Ratio Lifter (`vacant_cubic_relation`) -/

/-- Verified two-step sparse multiplication table for `Stage2.mulV 3 3 : V 3 × V 3 → V 6`. -/
def mulSpec33 : MulSpec where
  d1 := 3
  d2 := 3
  sumMons := [
    (6, 0, 0), (5, 1, 0), (5, 0, 1), (4, 2, 0), (4, 1, 1), (4, 0, 2), (3, 3, 0), (3, 2, 1),
    (3, 1, 2), (3, 0, 3), (2, 4, 0), (2, 3, 1), (2, 2, 2), (2, 1, 3), (2, 0, 4), (1, 5, 0),
    (1, 4, 1), (1, 3, 2), (1, 2, 3), (1, 1, 4), (1, 0, 5), (0, 6, 0), (0, 5, 1), (0, 4, 2),
    (0, 3, 3), (0, 2, 4), (0, 1, 5), (0, 0, 6)
  ]
  rawSums := [
    [(0, 0)], [(0, 1), (1, 0)], [(0, 2), (2, 0)], [(0, 3), (1, 1), (3, 0)],
    [(0, 4), (1, 2), (2, 1), (4, 0)], [(0, 5), (2, 2), (5, 0)], [(0, 6), (1, 3), (3, 1), (6, 0)],
    [(0, 7), (1, 4), (2, 3), (3, 2), (4, 1), (7, 0)],
    [(0, 8), (1, 5), (2, 4), (4, 2), (5, 1), (8, 0)],
    [(0, 9), (2, 5), (5, 2), (9, 0)], [(1, 6), (3, 3), (6, 1)],
    [(1, 7), (2, 6), (3, 4), (4, 3), (6, 2), (7, 1)],
    [(1, 8), (2, 7), (3, 5), (4, 4), (5, 3), (7, 2), (8, 1)],
    [(1, 9), (2, 8), (4, 5), (5, 4), (8, 2), (9, 1)], [(2, 9), (5, 5), (9, 2)],
    [(3, 6), (6, 3)], [(3, 7), (4, 6), (6, 4), (7, 3)],
    [(3, 8), (4, 7), (5, 6), (6, 5), (7, 4), (8, 3)],
    [(3, 9), (4, 8), (5, 7), (7, 5), (8, 4), (9, 3)],
    [(4, 9), (5, 8), (8, 5), (9, 4)], [(5, 9), (9, 5)], [(6, 6)], [(6, 7), (7, 6)],
    [(6, 8), (7, 7), (8, 6)], [(6, 9), (7, 8), (8, 7), (9, 6)],
    [(7, 9), (8, 8), (9, 7)], [(8, 9), (9, 8)], [(9, 9)]
  ]
  redRows := [
    [(0, 1)], [(1, 1)], [(2, 1), (3, 1)], [(2, -1), (4, 1), (6, 1)],
    [(2, 3), (4, -1), (5, 1), (7, 1), (10, 1)], [(2, -5), (4, 3), (5, -1), (8, 1), (11, 1)],
    [(2, 16), (4, -2), (5, 6), (7, 3), (9, 1), (12, 1)],
    [(2, -9), (4, 8), (5, -2), (8, 3), (13, 1)], [(2, 20), (5, 8), (9, 3), (14, 1)],
    [(2, -3), (5, -1), (7, -1), (15, 1)], [(2, 2), (4, -3), (8, -1), (16, 1)],
    [(2, -14), (4, -1), (5, -5), (7, -2), (9, -1), (17, 1)],
    [(2, -2), (4, -3), (5, -2), (7, -1), (8, -2), (18, 1)],
    [(2, -5), (4, -4), (5, -3), (8, -1), (9, -2), (19, 1)],
    [(2, -11), (5, -4), (9, -1), (20, 1)], [(21, 1)], [(22, 1)],
    [(2, -3), (5, -1), (7, -1), (23, 1)],
    [(2, 11), (4, -3), (5, 3), (7, 3), (8, -1), (24, 1)],
    [(2, -17), (4, 9), (5, -4), (7, -1), (8, 3), (9, -1), (25, 1)],
    [(2, 26), (4, -3), (5, 9), (8, -1), (9, 3), (26, 1)], [(2, -8), (5, -3), (9, -1), (27, 1)]
  ]

theorem mulSpec33_sound : mulSpec33.checkSound = true := by decide +kernel

private theorem mulSpec33_eq {M : ℕ} (hM : 0 < M) (u v : List ℕ) (t : Fin 22)
    (hlen6 : (Stage2.reducedMonList 6).length = 22) :
    finOfVec 6 (Stage2.mulV 3 3 (vecOfFin 3 fun i => (u.getD i.1 0 : ZMod M))
      (vecOfFin 3 fun j => (v.getD j.1 0 : ZMod M))) (t.cast hlen6.symm) =
    ((mulSpec33.mulMod M u v).getD t.1 0 : ZMod M) :=
  (mulSpec33.mulMod_eq_mulV mulSpec33_sound hM u v (t.cast hlen6.symm)).symm

/-- Mod-7 dual-number evaluation of a degree-3 list `f5` along `diskSpec Q`. -/
def evalDualZ7_3 (f5 : List ℕ) (Q : Disk11) : DualZ7 :=
  Stage2.evalV 3 (Stage2.mapV 3 DualZ7.ofConstHom
    (vecOfFin 3 fun i => ((f5.getD i.1 0 : ℕ) : ZMod 7)))
    (modSer5ToDualZ7 (diskX5 Q)) (modSer5ToDualZ7 (diskY5 Q)) (modSer5ToDualZ7 (diskZ5 Q))

/-- Computable mod-`7^5` evaluation of the `j`-th monomial of `V 3` at `diskSpec Q` (`m = 0`). -/
def evalMon3AtDisk5 (Q : Disk11) (j : ℕ) : ℕ :=
  let m := (Stage2.reducedMonList 3).getD j (0, 0, 0)
  let x := (diskX5 Q).c0
  let y := (diskY5 Q).c0
  let z := (diskZ5 Q).c0
  (x ^ m.1 * y ^ m.2.1 * z ^ m.2.2).val

private lemma evalMon3AtDisk5_eq (Q : Disk11) (j : Fin 10)
    (hlen3 : (Stage2.reducedMonList 3).length = 10) :
    (evalMon3AtDisk5 Q j.1 : ZMod (7 ^ 5)) =
      PadicInt.toZModPow 5 (Stage2.evalV 3
        (vecOfFin 3 (Pi.single (j.cast hlen3.symm) (1 : ℤ_[7])))
        (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2) := by
  have hev0 : ∀ f : PowerSeries ℤ_[7],
      evalPS (7 * (0 : ℤ_[7])) (dvd_mul_right 7 0) f = PowerSeries.coeff 0 f := fun f => by
    change evalPSFun (7 * 0) f = _; rw [mul_zero, evalPSFun_zero_arg, PowerSeries.coeff_zero_eq_constantCoeff]
  have hx5 : PadicInt.toZModPow 5 (diskParam Q 0).1 = (diskX5 Q).c0 := by
    change PadicInt.toZModPow 5 (evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec Q).xPS) = _
    rw [hev0]; exact congrArg ModSer5.c0 (toModSer5_coords Q).1
  have hy5 : PadicInt.toZModPow 5 (diskParam Q 0).2.1 = (diskY5 Q).c0 := by
    change PadicInt.toZModPow 5 (evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec Q).yPS) = _
    rw [hev0]; exact congrArg ModSer5.c0 (toModSer5_coords Q).2.1
  have hz5 : PadicInt.toZModPow 5 (diskParam Q 0).2.2 = (diskZ5 Q).c0 := by
    change PadicInt.toZModPow 5 (evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec Q).zPS) = _
    rw [hev0]; exact congrArg ModSer5.c0 (toModSer5_coords Q).2.2
  rw [Stage2.evalV, map_sum]
  rw [Finset.sum_eq_single ((Stage2.reducedMonEquivFin 3).symm (j.cast hlen3.symm))]
  · simp only [vecOfFin, Equiv.apply_symm_apply, Pi.single_eq_same, one_mul, map_mul, map_pow,
      hx5, hy5, hz5, evalMon3AtDisk5, ZMod.natCast_zmod_val]
    have hm := reducedMonEquivFin_symm_val 3 (j.cast hlen3.symm)
    have hgd : (Stage2.reducedMonList 3).getD j.1 (0, 0, 0) =
        (Stage2.reducedMonList 3).get (j.cast hlen3.symm) := by
      have hj : j.1 < (Stage2.reducedMonList 3).length := by omega
      simp [List.getD_eq_getElem?_getD, hj]
    rw [hm, hgd]
  · intro t _ hne
    have hne' : Stage2.reducedMonEquivFin 3 t ≠ j.cast hlen3.symm :=
      fun h => hne (by rw [← h, Equiv.symm_apply_apply])
    simp [vecOfFin, Pi.single_eq_of_ne hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Certificate for a degree-3 vacant-disk rational relation `F / G`. -/
structure VacantCubicCert where
  pos : Fin 3 → Disk11
  neg : Fin 3 → Disk11
  B3 : Fin 3 → Disk11
  G5 : List ℕ
  w1_5 : List ℕ
  piv10 : List ℕ
  free6 : List ℕ
  inv10_7 : List (List ℕ)
  C6_5 : List (List ℕ)
  F5 : List ℕ
  inv9_7 : List (List ℕ)
  ms : Fin 3 → ℕ

/-- Decidable verification of all mod-7 and mod-`7^5` linear-algebra and root conditions. -/
def VacantCubicCert.check (c : VacantCubicCert) : Bool :=
  (c.piv10.length == 10) && (c.free6.length == 6) &&
  (c.piv10.all fun x => decide (x < 22)) && (c.free6.all fun x => decide (x < 22)) &&
  ((List.range 10).all fun i => (List.range 10).all fun j => decide (i = j) || (c.piv10.getD i 0 != c.piv10.getD j 0)) &&
  (c.free6.all fun f => c.piv10.all fun p => f != p) &&
  (c.F5.length == 10) && (Nat.mod (c.F5.getD 9 0) M5 == 1) &&
  -- 1. `A10 * inv10_7 ≡ I_10 (mod 7)` where `A10[j, k] = (G * e_j)[piv10[k]]`
  (let MG5 := (List.range 10).map fun j => mulSpec33.mulMod M5 c.G5 (stdBasisList 10 j)
   let A10_7 := (List.range 10).map fun j =>
     (List.range 10).map fun k => Nat.mod ((MG5.getD j []).getD (c.piv10.getD k 0) 0) 7
   checkMatMulId 7 10 A10_7 c.inv10_7 &&
   -- 2. `C6_5` has exact sparsity (supported on `piv10 ∪ {free6[r]}` with `1` at `free6[r]`) and `C6_5 * MG5^T = 0 (mod 7^5)`
   ((List.range 6).all fun r =>
     let row := c.C6_5.getD r []
     let fc := c.free6.getD r 0
     (Nat.mod (row.getD fc 0) M5 == 1) &&
     ((List.range 22).all fun t =>
       if t == fc || c.piv10.any (fun p => p == t) then true else Nat.mod (row.getD t 0) M5 == 0) &&
     ((List.range 10).all fun j =>
       let v := MG5.getD j []
       let s := Nat.mod ((List.range 22).foldl (fun acc t => acc + row.getD t 0 * v.getD t 0) 0) M5
       s == 0)) &&
   -- 3. `M_F` (`9 × 10`): rows 0..5 = `C6_5 * (e_j * w1_5)`, rows 6..8 = `evalMon3AtDisk5 (pos r) j`
   (let colsW := (List.range 10).map fun j => mulSpec33.mulMod M5 (stdBasisList 10 j) c.w1_5
    let MF5 :=
      ((List.range 6).map fun r =>
        let rowC := c.C6_5.getD r []
        (List.range 10).map fun j =>
          let col := colsW.getD j []
          Nat.mod ((List.range 22).foldl (fun acc t => acc + rowC.getD t 0 * col.getD t 0) 0) M5) ++
      ([c.pos 0, c.pos 1, c.pos 2].map fun Q => (List.range 10).map fun j => evalMon3AtDisk5 Q j)
    let A9_7 := (List.range 9).map fun i => (List.range 9).map fun j => Nat.mod ((MF5.getD i []).getD j 0) 7
    checkMatMulId 7 9 A9_7 c.inv9_7 &&
    ((List.range 9).all fun i =>
      let row := MF5.getD i []
      Nat.mod ((List.range 10).foldl (fun acc j => acc + row.getD j 0 * c.F5.getD j 0) 0) M5 == 0)))

private lemma list_foldl_range_zmod {M : ℕ} (n : ℕ) (f : ℕ → ℕ) :
    (((List.range n).foldl (fun acc t => acc + f t) 0 : ℕ) : ZMod M) =
      ∑ t : Fin n, (f t.1 : ZMod M) := by
  have h : ∀ k (init : ℕ),
      (((List.range k).foldl (fun acc t => acc + f t) init : ℕ) : ZMod M) =
        (init : ZMod M) + ∑ t : Fin k, (f t.1 : ZMod M) := by
    intro k; induction k with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.cast_add, ih,
        Fin.sum_univ_castSucc, add_assoc]
      rfl
  simpa using h n 0

private lemma natCast_mod_zmod {M : ℕ} (a : ℕ) :
    ((Nat.mod a M : ℕ) : ZMod M) = (a : ZMod M) := by
  have h := congrArg (fun x : ℕ => (x : ZMod M)) (Nat.div_add_mod a M)
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at h; exact h

private lemma unpack_C6_row (c : VacantCubicCert)
    (hC6_chk : ((List.range 6).all fun r =>
      let row := c.C6_5.getD r []
      let fc := c.free6.getD r 0
      (Nat.mod (row.getD fc 0) M5 == 1) &&
      ((List.range 22).all fun t =>
        if t == fc || c.piv10.any (fun p => p == t) then true else Nat.mod (row.getD t 0) M5 == 0) &&
      ((List.range 10).all fun j =>
        let v := ((List.range 10).map fun j' => mulSpec33.mulMod M5 c.G5 (stdBasisList 10 j')).getD j []
        Nat.mod ((List.range 22).foldl (fun acc t => acc + row.getD t 0 * v.getD t 0) 0) M5 == 0)) = true)
    (r : Fin 6) :
    Nat.mod ((c.C6_5.getD r.1 []).getD (c.free6.getD r.1 0) 0) M5 = 1 ∧
    (∀ t : Fin 22,
      (if t.1 == c.free6.getD r.1 0 || c.piv10.any (fun p => p == t.1) then true
       else Nat.mod ((c.C6_5.getD r.1 []).getD t.1 0) M5 == 0) = true) ∧
    (∀ j : Fin 10,
      Nat.mod ((List.range 22).foldl (fun acc t => acc + (c.C6_5.getD r.1 []).getD t 0 *
        (((List.range 10).map fun j' => mulSpec33.mulMod M5 c.G5 (stdBasisList 10 j')).getD j.1 []).getD t 0) 0) M5 = 0) := by
  have hr := List.all_eq_true.mp hC6_chk r.1 (List.mem_range.mpr r.2)
  rcases Bool.and_eq_true_iff.mp hr with ⟨hr12, hr3⟩
  rcases Bool.and_eq_true_iff.mp hr12 with ⟨hr1, hr2⟩
  exact ⟨beq_iff_eq.mp hr1,
    fun t => List.all_eq_true.mp hr2 t.1 (List.mem_range.mpr t.2),
    fun j => beq_iff_eq.mp (List.all_eq_true.mp hr3 j.1 (List.mem_range.mpr j.2))⟩

private lemma nodup9_facts {p0 p1 p2 n0 n1 n2 b0 b1 b2 : Disk11}
    (hnd : ([p0, p1, p2, n0, n1, n2, b0, b1, b2] : List Disk11).Nodup) :
    Function.Injective ![n0, n1, n2] ∧
    Function.Injective ![b0, b1, b2] ∧
    (∀ a b : Fin 3, ![n0, n1, n2] a ≠ ![b0, b1, b2] b) ∧
    (∀ a b : Fin 3, ![p0, p1, p2] a ≠ ![b0, b1, b2] b) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab; by_contra hne; fin_cases a <;> fin_cases b <;> simp_all
  · intro a b hab; by_contra hne; fin_cases a <;> fin_cases b <;> simp_all
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

private lemma vacant_C6_mod5 (c : VacantCubicCert)
    (hp10_len : c.piv10.length = 10)
    (hC6_chk : ((List.range 6).all fun r =>
      let row := c.C6_5.getD r []
      let fc := c.free6.getD r 0
      (Nat.mod (row.getD fc 0) M5 == 1) &&
      ((List.range 22).all fun t =>
        if t == fc || c.piv10.any (fun p => p == t) then true else Nat.mod (row.getD t 0) M5 == 0) &&
      ((List.range 10).all fun j =>
        let v := ((List.range 10).map fun j' => mulSpec33.mulMod M5 c.G5 (stdBasisList 10 j')).getD j []
        Nat.mod ((List.range 22).foldl (fun acc t => acc + row.getD t 0 * v.getD t 0) 0) M5 == 0)) = true)
    (pivF : Fin 10 → Fin 22) (freeF : Fin 6 → Fin 22)
    (hpiv_val : ∀ k : Fin 10, (pivF k).1 = c.piv10.getD k.1 0)
    (hfree_val : ∀ r : Fin 6, (freeF r).1 = c.free6.getD r.1 0)
    (hpivF_inj : Function.Injective pivF)
    (hfree_ne_piv : ∀ (r : Fin 6) (k : Fin 10), freeF r ≠ pivF k)
    (MG : Matrix (Fin 10) (Fin 22) ℤ_[7])
    (hMG_5 : ∀ (j : Fin 10) (t : Fin 22),
      PadicInt.toZModPow 5 (MG j t) = ((mulSpec33.mulMod M5 c.G5 (stdBasisList 10 j.1)).getD t.1 0 : ZMod (7 ^ 5)))
    (hA10_unit : IsUnit (MG.submatrix id pivF).det) :
    let A10 := MG.submatrix id pivF
    let cPiv : Fin 6 → (Fin 10 → ℤ_[7]) := fun r => -(A10⁻¹ *ᵥ fun j => MG j (freeF r))
    let C6_Z7 : Matrix (Fin 6) (Fin 22) ℤ_[7] := Matrix.of fun r t =>
      (∑ k : Fin 10, if pivF k = t then cPiv r k else 0) + (if freeF r = t then 1 else 0)
    C6_Z7.map (PadicInt.toZModPow 5) = matOfRows (7 ^ 5) 6 22 c.C6_5 := by
  intro A10 cPiv C6_Z7
  let φ5 : ℤ_[7] →+* ZMod (7 ^ 5) := PadicInt.toZModPow 5
  have hM5mod : ∀ a : ℕ, ((Nat.mod a M5 : ℕ) : ZMod (7 ^ 5)) = (a : ZMod (7 ^ 5)) := fun a => by
    rw [M5_eq_pow, natCast_mod_zmod]
  have hA5_inv : A10⁻¹.map φ5 * A10.map φ5 = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul A10 hA10_unit, Matrix.map_one _ (map_zero _) (map_one _)]
  have hcPiv5 : ∀ (r : Fin 6) (k : Fin 10), φ5 (cPiv r k) = ((c.C6_5.getD r.1 []).getD (pivF k).1 0 : ZMod (7 ^ 5)) := by
    intro r
    rcases unpack_C6_row c hC6_chk r with ⟨hfc1, hsp, hkill5⟩
    have heq_mul : A10.map φ5 *ᵥ (fun k => φ5 (cPiv r k)) =
        A10.map φ5 *ᵥ (fun k => ((c.C6_5.getD r.1 []).getD (pivF k).1 0 : ZMod (7 ^ 5))) := by
      ext j
      have hlhs : (A10.map φ5 *ᵥ fun k => φ5 (cPiv r k)) j = -φ5 (MG j (freeF r)) := by
        have h1 : (A10 *ᵥ cPiv r) j = -MG j (freeF r) := by
          dsimp only [cPiv]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A10 hA10_unit, Matrix.one_mulVec]; rfl
        rw [← map_neg, ← h1]
        generalize A10 = B, cPiv r = u
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
      rw [hlhs]
      have hkj := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) (hkill5 j)
      rw [hM5mod, list_foldl_range_zmod, Nat.cast_zero] at hkj
      simp only [Nat.cast_mul] at hkj
      have hterm : ∀ t : Fin 22, φ5 (MG j t) =
          ((((List.range 10).map fun j' => mulSpec33.mulMod M5 c.G5 (stdBasisList 10 j')).getD j.1 []).getD t.1 0 : ZMod (7 ^ 5)) := fun t => by
        rw [hMG_5 j t]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2,
          Option.map_some, Option.getD_some]
      have hsum22 : ∑ t : Fin 22, ((c.C6_5.getD r.1 []).getD t.1 0 : ZMod (7 ^ 5)) * φ5 (MG j t) = 0 := by
        simp_rw [hterm]; exact hkj
      have hsplit : ∑ t : Fin 22, ((c.C6_5.getD r.1 []).getD t.1 0 : ZMod (7 ^ 5)) * φ5 (MG j t) =
          (∑ k : Fin 10, ((c.C6_5.getD r.1 []).getD (pivF k).1 0 : ZMod (7 ^ 5)) * φ5 (MG j (pivF k))) +
          φ5 (MG j (freeF r)) := by
        let S : Finset (Fin 22) := insert (freeF r) (Finset.univ.image pivF)
        have hsub : ∑ t : Fin 22, ((c.C6_5.getD r.1 []).getD t.1 0 : ZMod (7 ^ 5)) * φ5 (MG j t) =
            ∑ t ∈ S, ((c.C6_5.getD r.1 []).getD t.1 0 : ZMod (7 ^ 5)) * φ5 (MG j t) := by
          symm; refine Finset.sum_subset (Finset.subset_univ S) fun t _ ht => ?_
          have hnot_fc : t.1 ≠ c.free6.getD r.1 0 := fun h => ht (Finset.mem_insert.mpr (Or.inl (Fin.ext (h.trans (hfree_val r).symm))))
          have hnot_p : c.piv10.any (fun p => p == t.1) = false := by
            rw [Bool.eq_false_iff]; intro ha; rw [List.any_eq_true] at ha
            rcases ha with ⟨p, hp, hpt⟩; rw [beq_iff_eq] at hpt
            obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hp
            have hkt : pivF ⟨k, hp10_len ▸ hk_lt⟩ = t := by
              apply Fin.ext; rw [hpiv_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
              exact hpt
            exact ht (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨k, hp10_len ▸ hk_lt⟩, Finset.mem_univ _, hkt⟩)))
          have hspt := hsp t
          have hbe : (t.1 == c.free6.getD r.1 0) = false := beq_false_of_ne hnot_fc
          rw [hbe, hnot_p] at hspt; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hspt
          have hz := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hspt
          rw [hM5mod, Nat.cast_zero] at hz; rw [hz, zero_mul]
        rw [hsub, Finset.sum_insert (by simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact fun k h => hfree_ne_piv r k h.symm),
          Finset.sum_image (fun a _ b _ h => hpivF_inj h)]
        have h1 : ((c.C6_5.getD r.1 []).getD (freeF r).1 0 : ZMod (7 ^ 5)) = 1 := by
          rw [hfree_val r]
          have h := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hfc1
          rwa [hM5mod, Nat.cast_one] at h
        rw [h1, one_mul, add_comm]
      rw [hsplit] at hsum22
      change -φ5 (MG j (freeF r)) = ∑ k : Fin 10, φ5 (MG j (pivF k)) * ((c.C6_5.getD r.1 []).getD (pivF k).1 0 : ZMod (7 ^ 5))
      have hcomm : ∑ k : Fin 10, φ5 (MG j (pivF k)) * ((c.C6_5.getD r.1 []).getD (pivF k).1 0 : ZMod (7 ^ 5)) =
          ∑ k : Fin 10, ((c.C6_5.getD r.1 []).getD (pivF k).1 0 : ZMod (7 ^ 5)) * φ5 (MG j (pivF k)) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]; exact (eq_neg_of_add_eq_zero_left hsum22).symm
    have hv := congrArg (fun v => A10⁻¹.map φ5 *ᵥ v) heq_mul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA5_inv, Matrix.one_mulVec, Matrix.one_mulVec] at hv
    exact fun k => congrFun hv k
  ext r t
  rcases unpack_C6_row c hC6_chk r with ⟨hfc1, hsp, _⟩
  simp only [Matrix.map_apply, C6_Z7, Matrix.of_apply, map_add, map_sum, matOfRows]
  by_cases hfr : freeF r = t
  · subst hfr
    have h0 : ∑ k : Fin 10, φ5 (if pivF k = freeF r then cPiv r k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [(hfree_ne_piv r k).symm]
    rw [h0, zero_add]; simp only [↓reduceIte, map_one]; rw [hfree_val r]
    have h := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hfc1
    rw [hM5mod, Nat.cast_one] at h; exact h.symm
  · rw [ite_eq_right (fun h => absurd h hfr), map_zero, add_zero]
    by_cases hp : ∃ k : Fin 10, pivF k = t
    · rcases hp with ⟨k, rfl⟩
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]; exact hcPiv5 r k
      · intro k' _ hne; rw [ite_eq_right (fun h => absurd (hpivF_inj h) hne), map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hp
      rw [Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (fun h => absurd h (hp k)), map_zero]]
      have hnot_fc : (t.1 == c.free6.getD r.1 0) = false :=
        beq_false_of_ne (fun h => hfr (Fin.ext ((hfree_val r).trans h.symm)))
      have hnot_p : c.piv10.any (fun p => p == t.1) = false := by
        rw [Bool.eq_false_iff]; intro ha; rw [List.any_eq_true] at ha
        rcases ha with ⟨p, hpm, hpt⟩; rw [beq_iff_eq] at hpt
        obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hpm
        exact hp ⟨k, hp10_len ▸ hk_lt⟩ (Fin.ext (by
          rw [hpiv_val]; simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]; exact hpt))
      have hspt := hsp t
      rw [hnot_fc, hnot_p] at hspt; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hspt
      have hz := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hspt
      rw [hM5mod, Nat.cast_zero] at hz; exact hz.symm

private lemma vacant_build_C6 (c : VacantCubicCert)
    (hp10_len : c.piv10.length = 10) (hf6_len : c.free6.length = 6)
    (hp10_lt : ∀ x ∈ c.piv10, x < 22) (hf6_lt : ∀ x ∈ c.free6, x < 22)
    (hp10_nodup : ∀ i < 10, ∀ j < 10, i = j ∨ c.piv10.getD i 0 ≠ c.piv10.getD j 0)
    (hf6_disj : ∀ f ∈ c.free6, ∀ p ∈ c.piv10, f ≠ p)
    (hA10_id : checkMatMulId 7 10
      ((List.range 10).map fun j => (List.range 10).map fun k =>
        Nat.mod ((((List.range 10).map fun j' => mulSpec33.mulMod M5 c.G5 (stdBasisList 10 j')).getD j []).getD (c.piv10.getD k 0) 0) 7)
      c.inv10_7 = true)
    (hC6_chk : ((List.range 6).all fun r =>
      let row := c.C6_5.getD r []
      let fc := c.free6.getD r 0
      (Nat.mod (row.getD fc 0) M5 == 1) &&
      ((List.range 22).all fun t =>
        if t == fc || c.piv10.any (fun p => p == t) then true else Nat.mod (row.getD t 0) M5 == 0) &&
      ((List.range 10).all fun j =>
        let v := ((List.range 10).map fun j' => mulSpec33.mulMod M5 c.G5 (stdBasisList 10 j')).getD j []
        Nat.mod ((List.range 22).foldl (fun acc t => acc + row.getD t 0 * v.getD t 0) 0) M5 == 0)) = true)
    (G : Stage2.V 3 ℤ_[7])
    (hG5 : ∀ i : Fin (Stage2.reducedMonList 3).length,
      PadicInt.toZModPow 5 (finOfVec 3 G i) = (c.G5.getD i.1 0 : ZMod (7 ^ 5))) :
    ∃ (C6_Z7 : Matrix (Fin 6) (Fin 22) ℤ_[7]),
      (∀ (r : Fin 6) (h : Stage2.V 3 ℚ_[7]) (hlen6 : (Stage2.reducedMonList 6).length = 22),
        (C6_Z7.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ fun t : Fin 22 =>
          finOfVec 6 (Stage2.mulV 3 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G) h) (t.cast hlen6.symm)) r = 0) ∧
      C6_Z7.map (PadicInt.toZModPow 5) = matOfRows (7 ^ 5) 6 22 c.C6_5 := by
  have hlen3 : (Stage2.reducedMonList 3).length = 10 := by decide
  have hlen6 : (Stage2.reducedMonList 6).length = 22 := by decide
  let φQ : ℤ_[7] →+* ℚ_[7] := algebraMap ℤ_[7] ℚ_[7]
  let φ5 : ℤ_[7] →+* ZMod (7 ^ 5) := PadicInt.toZModPow 5
  let φ7 : ℤ_[7] →+* ZMod 7 := PadicInt.toZMod
  let cast57 : ZMod (7 ^ 5) →+* ZMod 7 := ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
  have hcast57 : ∀ x : ℤ_[7], cast57 (φ5 x) = φ7 x := fun x => toZMod_comp_toZModPow 5 (by omega) x
  have hmem_getD : ∀ {L : List ℕ} {n : ℕ} (k : Fin n), L.length = n → L.getD k.1 0 ∈ L := fun {L n} k hl => by
    have hk : k.1 < L.length := hl ▸ k.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact List.getElem_mem hk
  let pivF : Fin 10 → Fin 22 := fun k => ⟨c.piv10.getD k.1 0, hp10_lt _ (hmem_getD k hp10_len)⟩
  let freeF : Fin 6 → Fin 22 := fun r => ⟨c.free6.getD r.1 0, hf6_lt _ (hmem_getD r hf6_len)⟩
  have hpivF_inj : Function.Injective pivF := fun k1 k2 h => by
    by_contra hne
    rcases hp10_nodup k1.1 k1.2 k2.1 k2.2 with heq | hne'
    · exact hne (Fin.ext heq)
    · exact hne' (congrArg Fin.val h)
  have hfree_ne_piv : ∀ (r : Fin 6) (k : Fin 10), freeF r ≠ pivF k := fun r k h =>
    hf6_disj _ (hmem_getD r hf6_len) _ (hmem_getD k hp10_len) (congrArg Fin.val h)
  let e3 : Fin 10 → Stage2.V 3 ℤ_[7] := fun j => vecOfFin 3 (Pi.single (j.cast hlen3.symm) (1 : ℤ_[7]))
  have he3_mod : ∀ (j : Fin 10),
      Stage2.mapV 3 φ5 (e3 j) = vecOfFin 3 fun i => ((stdBasisList 10 j.1).getD i.1 0 : ZMod (7 ^ 5)) := fun j => by
    ext t; simp only [Stage2.mapV, e3, vecOfFin, Pi.single_apply,
      stdBasisList_getD 10 j.1 (Stage2.reducedMonEquivFin 3 t).1 (by rw [← hlen3]; exact (Stage2.reducedMonEquivFin 3 t).2)]
    by_cases ht : Stage2.reducedMonEquivFin 3 t = j.cast hlen3.symm
    · simp [ht]
    · have ht1 : (Stage2.reducedMonEquivFin 3 t).1 ≠ j.1 := fun h => ht (Fin.ext h)
      simp [ht, ht1]
  have hG5_vec : Stage2.mapV 3 φ5 G = vecOfFin 3 fun i => (c.G5.getD i.1 0 : ZMod (7 ^ 5)) := by
    ext t; simp only [Stage2.mapV, vecOfFin]
    simpa only [finOfVec, Equiv.symm_apply_apply] using hG5 (Stage2.reducedMonEquivFin 3 t)
  let MG : Matrix (Fin 10) (Fin 22) ℤ_[7] := Matrix.of fun j t =>
    finOfVec 6 (Stage2.mulV 3 3 G (e3 j)) (t.cast hlen6.symm)
  have hMG_5 : ∀ (j : Fin 10) (t : Fin 22),
      φ5 (MG j t) = ((mulSpec33.mulMod M5 c.G5 (stdBasisList 10 j.1)).getD t.1 0 : ZMod (7 ^ 5)) := fun j t => by
    have h1 := congrFun (Stage2.mapV_mulV 3 3 φ5 G (e3 j)) ((Stage2.reducedMonEquivFin 6).symm (t.cast hlen6.symm))
    change φ5 (MG j t) = finOfVec 6 (Stage2.mulV 3 3 (Stage2.mapV 3 φ5 G) (Stage2.mapV 3 φ5 (e3 j))) (t.cast hlen6.symm) at h1
    rw [h1, hG5_vec, he3_mod j, M5_eq_pow]
    exact mulSpec33_eq (M := 7 ^ 5) (by decide) _ _ t hlen6
  let A10 : Matrix (Fin 10) (Fin 10) ℤ_[7] := MG.submatrix id pivF
  have hA10_mod7 : A10.map φ7 = matOfRows 7 10 10
      ((List.range 10).map fun j => (List.range 10).map fun k =>
        Nat.mod (((List.range 10).map fun j' => mulSpec33.mulMod M5 c.G5 (stdBasisList 10 j')).getD j [] |>.getD (c.piv10.getD k 0) 0) 7) := by
    ext j k
    simp only [Matrix.map_apply, A10, Matrix.submatrix_apply, id_eq, ← hcast57, hMG_5 j (pivF k),
      matOfRows, Matrix.of_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range j.2, List.getElem?_range k.2, Option.map_some, Option.getD_some,
      natCast_mod_zmod, map_natCast]
    rfl
  have hA10_unit : IsUnit A10.det :=
    isUnit_det_of_mod7_inv A10 (matOfRows 7 10 10 c.inv10_7)
      (by rw [hA10_mod7]; exact checkMatMulId_sound _ _ hA10_id)
  let cPiv : Fin 6 → (Fin 10 → ℤ_[7]) := fun r => -(A10⁻¹ *ᵥ fun j => MG j (freeF r))
  let C6_Z7 : Matrix (Fin 6) (Fin 22) ℤ_[7] := Matrix.of fun r t =>
    (∑ k : Fin 10, if pivF k = t then cPiv r k else 0) + (if freeF r = t then 1 else 0)
  have hC6_mulVecQ : ∀ (v : Fin 22 → ℚ_[7]) (r : Fin 6),
      (C6_Z7.map φQ *ᵥ v) r = (∑ k : Fin 10, φQ (cPiv r k) * v (pivF k)) + v (freeF r) := fun v r => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, C6_Z7, Matrix.of_apply, map_add, map_sum, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (pivF k)]
      · simp
      · intro t _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single (freeF r)]
      · simp
      · intro t _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨C6_Z7, ?_, ?_⟩
  · intro r h hlen6'
    have hh_sum : h = ∑ j : Fin 10, finOfVec 3 h (j.cast hlen3.symm) • Stage2.mapV 3 φQ (e3 j) := by
      ext m; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Stage2.mapV, e3, vecOfFin, finOfVec, Pi.single_apply]
      rw [Finset.sum_eq_single ((Stage2.reducedMonEquivFin 3 m).cast hlen3)]
      · simp
      · intro j _ hne
        have hne' : Stage2.reducedMonEquivFin 3 m ≠ j.cast hlen3.symm := fun he => hne (Fin.ext (congrArg Fin.val he).symm)
        simp [hne']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hmul_sum : (fun t : Fin 22 => finOfVec 6 (Stage2.mulV 3 3 (Stage2.mapV 3 φQ G) h) (t.cast hlen6'.symm)) =
        ∑ j : Fin 10, finOfVec 3 h (j.cast hlen3.symm) • (fun t : Fin 22 => φQ (MG j t)) := by
      conv_lhs => rw [hh_sum, map_sum]
      ext t
      simp only [finOfVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmv := congrFun (Stage2.mapV_mulV 3 3 φQ G (e3 j)) ((Stage2.reducedMonEquivFin 6).symm (t.cast hlen6.symm))
      change h ((Stage2.reducedMonEquivFin 3).symm (j.cast hlen3.symm)) *
        Stage2.mulV 3 3 (Stage2.mapV 3 φQ G) (Stage2.mapV 3 φQ (e3 j)) ((Stage2.reducedMonEquivFin 6).symm (t.cast hlen6.symm)) =
        h ((Stage2.reducedMonEquivFin 3).symm (j.cast hlen3.symm)) *
        φQ (Stage2.mulV 3 3 G (e3 j) ((Stage2.reducedMonEquivFin 6).symm (t.cast hlen6.symm)))
      rw [← hmv]; rfl
    rw [hmul_sum, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hC6_mulVecQ]
    have hkill_j : (∑ k : Fin 10, φQ (cPiv r k) * φQ (MG j (pivF k))) + φQ (MG j (freeF r)) = 0 := by
      have hZ : (∑ k : Fin 10, MG j (pivF k) * cPiv r k) + MG j (freeF r) = 0 := by
        have h1 : (A10 *ᵥ cPiv r) j = -(MG j (freeF r)) := by
          dsimp only [cPiv]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A10 hA10_unit, Matrix.one_mulVec]; rfl
        change (A10 *ᵥ cPiv r) j + MG j (freeF r) = 0; rw [h1, neg_add_cancel]
      have hq := congrArg φQ hZ
      rw [map_add, map_sum, map_zero] at hq
      rw [← hq]; congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_comm]
    rw [hkill_j, mul_zero]
  · exact vacant_C6_mod5 c hp10_len hC6_chk pivF freeF (fun _ => rfl) (fun _ => rfl) hpivF_inj hfree_ne_piv MG hMG_5 hA10_unit

private lemma vacant_build_MF (c : VacantCubicCert)
    (hF5_9 : Nat.mod (c.F5.getD 9 0) M5 = 1)
    (hA9_id :
      let colsW := (List.range 10).map fun j => mulSpec33.mulMod M5 (stdBasisList 10 j) c.w1_5
      let MF5 :=
        ((List.range 6).map fun r =>
          let rowC := c.C6_5.getD r []
          (List.range 10).map fun j =>
            let col := colsW.getD j []
            Nat.mod ((List.range 22).foldl (fun acc t => acc + rowC.getD t 0 * col.getD t 0) 0) M5) ++
        ([c.pos 0, c.pos 1, c.pos 2].map fun Q => (List.range 10).map fun j => evalMon3AtDisk5 Q j)
      checkMatMulId 7 9
        ((List.range 9).map fun i => (List.range 9).map fun j => Nat.mod ((MF5.getD i []).getD j 0) 7)
        c.inv9_7 = true)
    (hMF_ker5 :
      let colsW := (List.range 10).map fun j => mulSpec33.mulMod M5 (stdBasisList 10 j) c.w1_5
      let MF5 :=
        ((List.range 6).map fun r =>
          let rowC := c.C6_5.getD r []
          (List.range 10).map fun j =>
            let col := colsW.getD j []
            Nat.mod ((List.range 22).foldl (fun acc t => acc + rowC.getD t 0 * col.getD t 0) 0) M5) ++
        ([c.pos 0, c.pos 1, c.pos 2].map fun Q => (List.range 10).map fun j => evalMon3AtDisk5 Q j)
      ((List.range 9).all fun i =>
        let row := MF5.getD i []
        Nat.mod ((List.range 10).foldl (fun acc j => acc + row.getD j 0 * c.F5.getD j 0) 0) M5 == 0) = true)
    (G w1 : Stage2.V 3 ℤ_[7])
    (hw1_5 : ∀ i : Fin (Stage2.reducedMonList 3).length,
      PadicInt.toZModPow 5 (finOfVec 3 w1 i) = (c.w1_5.getD i.1 0 : ZMod (7 ^ 5)))
    (C6_Z7 : Matrix (Fin 6) (Fin 22) ℤ_[7])
    (hC6_kill_G : ∀ (r : Fin 6) (h : Stage2.V 3 ℚ_[7]) (hlen6 : (Stage2.reducedMonList 6).length = 22),
      (C6_Z7.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ fun t : Fin 22 =>
        finOfVec 6 (Stage2.mulV 3 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G) h) (t.cast hlen6.symm)) r = 0)
    (hC6_mod5 : C6_Z7.map (PadicInt.toZModPow 5) = matOfRows (7 ^ 5) 6 22 c.C6_5)
    (hG_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G ≠ 0)
    (R6 Dpos Dneg DB3 : Stage2.Div ℚ_[7])
    (hR6_eq : Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G) hG_ne = R6 + (Dneg + DB3))
    (hR6_nn : 0 ≤ R6) (hDpos_nn : 0 ≤ Dpos) (hdeg_R6 : Stage2.degDiv R6 = 6) (hdeg_pos : Stage2.degDiv Dpos = 3)
    (hDpos_def : Dpos = ∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (c.pos r) 0)) (1 : ℤ))
    (hw1_le : ∀ hw1_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) w1 ≠ 0,
      Dneg + DB3 ≤ Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) w1) hw1_ne)
    (hF_c1 : (evalDualZ7_3 c.F5 (c.B3 0)).c1 ≠ 0) :
    ∃ (F : Stage2.V 3 ℤ_[7]), Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F ≠ 0 ∧
      (∀ i : Fin (Stage2.reducedMonList 3).length,
        PadicInt.toZModPow 5 (finOfVec 3 F i) = (c.F5.getD i.1 0 : ZMod (7 ^ 5))) ∧
      Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F ∈ Stage2.homSpace 3 (R6 + Dpos) := by
  have hlen3 : (Stage2.reducedMonList 3).length = 10 := by decide
  have hlen6 : (Stage2.reducedMonList 6).length = 22 := by decide
  let φQ : ℤ_[7] →+* ℚ_[7] := algebraMap ℤ_[7] ℚ_[7]
  let φ5 : ℤ_[7] →+* ZMod (7 ^ 5) := PadicInt.toZModPow 5
  let φ7 : ℤ_[7] →+* ZMod 7 := PadicInt.toZMod
  let cast57 : ZMod (7 ^ 5) →+* ZMod 7 := ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
  have hcast57 : ∀ x : ℤ_[7], cast57 (φ5 x) = φ7 x := fun x => toZMod_comp_toZModPow 5 (by omega) x
  let e3 : Fin 10 → Stage2.V 3 ℤ_[7] := fun j => vecOfFin 3 (Pi.single (j.cast hlen3.symm) (1 : ℤ_[7]))
  have he3_mod : ∀ (j : Fin 10),
      Stage2.mapV 3 φ5 (e3 j) = vecOfFin 3 fun i => ((stdBasisList 10 j.1).getD i.1 0 : ZMod (7 ^ 5)) := fun j => by
    ext t; simp only [Stage2.mapV, e3, vecOfFin, Pi.single_apply,
      stdBasisList_getD 10 j.1 (Stage2.reducedMonEquivFin 3 t).1 (by rw [← hlen3]; exact (Stage2.reducedMonEquivFin 3 t).2)]
    by_cases ht : Stage2.reducedMonEquivFin 3 t = j.cast hlen3.symm
    · simp [ht]
    · have ht1 : (Stage2.reducedMonEquivFin 3 t).1 ≠ j.1 := fun h => ht (Fin.ext h)
      simp [ht, ht1]
  have hw1_5_vec : Stage2.mapV 3 φ5 w1 = vecOfFin 3 fun i => (c.w1_5.getD i.1 0 : ZMod (7 ^ 5)) := by
    ext t; simp only [Stage2.mapV, vecOfFin]
    simpa only [finOfVec, Equiv.symm_apply_apply] using hw1_5 (Stage2.reducedMonEquivFin 3 t)
  let M_F : Matrix (Fin 9) (Fin 10) ℤ_[7] := Matrix.of fun i j =>
    if hi : i.1 < 6 then
      (C6_Z7 *ᵥ fun t : Fin 22 => finOfVec 6 (Stage2.mulV 3 3 (e3 j) w1) (t.cast hlen6.symm)) ⟨i.1, hi⟩
    else
      let r : Fin 3 := ⟨i.1 - 6, by omega⟩
      Stage2.evalV 3 (e3 j) (diskParam (c.pos r) 0).1 (diskParam (c.pos r) 0).2.1 (diskParam (c.pos r) 0).2.2
  let colsW := (List.range 10).map fun j => mulSpec33.mulMod M5 (stdBasisList 10 j) c.w1_5
  let MF5 :=
    ((List.range 6).map fun r =>
      let rowC := c.C6_5.getD r []
      (List.range 10).map fun j =>
        let col := colsW.getD j []
        Nat.mod ((List.range 22).foldl (fun acc t => acc + rowC.getD t 0 * col.getD t 0) 0) M5) ++
    ([c.pos 0, c.pos 1, c.pos 2].map fun Q => (List.range 10).map fun j => evalMon3AtDisk5 Q j)
  have hMF_mod5 : ∀ (i : Fin 9) (j : Fin 10),
      φ5 (M_F i j) = ((MF5.getD i.1 []).getD j.1 0 : ZMod (7 ^ 5)) := by
    intro i j
    by_cases hi : i.1 < 6
    · have hrow : MF5.getD i.1 [] = (List.range 10).map fun j' =>
          Nat.mod ((List.range 22).foldl (fun acc t => acc + (c.C6_5.getD i.1 []).getD t 0 * (colsW.getD j' []).getD t 0) 0) M5 := by
        dsimp only [MF5]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
        simp [List.getElem?_map, List.getElem?_range hi]
      rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2]
      simp only [Option.map_some, Option.getD_some, M5_eq_pow, natCast_mod_zmod, list_foldl_range_zmod, Nat.cast_mul]
      simp only [M_F, Matrix.of_apply, hi, ↓reduceDIte, Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hC := congrFun (congrFun hC6_mod5 ⟨i.1, hi⟩) t
      simp only [Matrix.map_apply, matOfRows, Matrix.of_apply] at hC
      rw [hC]; congr 1
      have h1 := congrFun (Stage2.mapV_mulV 3 3 φ5 (e3 j) w1) ((Stage2.reducedMonEquivFin 6).symm (t.cast hlen6.symm))
      change φ5 (finOfVec 6 (Stage2.mulV 3 3 (e3 j) w1) (t.cast hlen6.symm)) =
        finOfVec 6 (Stage2.mulV 3 3 (Stage2.mapV 3 φ5 (e3 j)) (Stage2.mapV 3 φ5 w1)) (t.cast hlen6.symm) at h1
      rw [h1, he3_mod j, hw1_5_vec, mulSpec33_eq (M := 7 ^ 5) (by decide) _ _ t hlen6]
      simp [colsW, M5_eq_pow, List.getD_eq_getElem?_getD]
    · have hi6 : 6 ≤ i.1 := by omega
      let r : Fin 3 := ⟨i.1 - 6, by omega⟩
      have hrow : MF5.getD i.1 [] = (List.range 10).map fun j' => evalMon3AtDisk5 (c.pos r) j' := by
        dsimp only [MF5]
        have hlenL : ((List.range 6).map fun r' =>
            (List.range 10).map fun j' =>
              Nat.mod ((List.range 22).foldl (fun acc t => acc + (c.C6_5.getD r' []).getD t 0 * (colsW.getD j' []).getD t 0) 0) M5).length = 6 := by simp
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenL]
        have hr_cases : i.1 - 6 = 0 ∨ i.1 - 6 = 1 ∨ i.1 - 6 = 2 := by omega
        rcases hr_cases with h0 | h1 | h2
        · have hr0 : r = 0 := Fin.ext h0; rw [h0, hr0]; rfl
        · have hr1 : r = 1 := Fin.ext h1; rw [h1, hr1]; rfl
        · have hr2 : r = 2 := Fin.ext h2; rw [h2, hr2]; rfl
      rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2]
      simp only [Option.map_some, Option.getD_some, M_F, Matrix.of_apply, hi, ↓reduceDIte]
      exact (evalMon3AtDisk5_eq (c.pos r) j hlen3).symm
  let e10 : Fin 9 ⊕ Fin 1 ≃ Fin 10 :=
    { toFun := fun s => match s with | Sum.inl i => ⟨i.1, by omega⟩ | Sum.inr _ => ⟨9, by omega⟩
      invFun := fun t => if ht : t.1 < 9 then Sum.inl ⟨t.1, ht⟩ else Sum.inr 0
      left_inv := fun s => by cases s with | inl i => simp [i.2] | inr j => fin_cases j; simp
      right_inv := fun t => by
        by_cases ht : t.1 < 9
        · apply Fin.ext; simp [ht]
        · apply Fin.ext; simp [ht]; omega }
  have hA9_mod7 : (M_F.submatrix id (e10 ∘ Sum.inl)).map φ7 =
      matOfRows 7 9 9 ((List.range 9).map fun i => (List.range 9).map fun j => Nat.mod ((MF5.getD i []).getD j 0) 7) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply, e10, Equiv.coe_fn_mk,
      ← hcast57, hMF_mod5 i ⟨j.1, by omega⟩, matOfRows, Matrix.of_apply, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range i.2, List.getElem?_range j.2, Option.map_some, Option.getD_some,
      natCast_mod_zmod, map_natCast]
  have hA9_unit : IsUnit (M_F.submatrix id (e10 ∘ Sum.inl)).det :=
    isUnit_det_of_mod7_inv _ (matOfRows 7 9 9 c.inv9_7)
      (by rw [hA9_mod7]; exact checkMatMulId_sound _ _ hA9_id)
  have hw1_ne : Stage2.mapV 3 φQ w1 ≠ 0 := fun h0 => by
    have h7 : Stage2.mapV 3 φ7 w1 = 0 := by ext t; simp [Stage2.mapV, PadicInt.coe_eq_zero.mp (congrFun h0 t)]
    have hrow0 : ∀ j : Fin 9, (M_F.submatrix id (e10 ∘ Sum.inl)).map φ7 0 j = 0 := fun j => by
      simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply, e10, M_F, Matrix.of_apply,
        show (0 : Fin 9).1 < 6 by decide, ↓reduceDIte, Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hmv := congrFun (Stage2.mapV_mulV 3 3 φ7 (e3 ⟨j.1, by omega⟩) w1) ((Stage2.reducedMonEquivFin 6).symm (t.cast hlen6.symm))
      change φ7 (C6_Z7 0 t) * φ7 (finOfVec 6 (Stage2.mulV 3 3 (e3 ⟨j.1, by omega⟩) w1) (t.cast hlen6.symm)) = 0
      rw [show φ7 (finOfVec 6 (Stage2.mulV 3 3 (e3 ⟨j.1, by omega⟩) w1) (t.cast hlen6.symm)) =
        finOfVec 6 (Stage2.mulV 3 3 (Stage2.mapV 3 φ7 (e3 ⟨j.1, by omega⟩)) (Stage2.mapV 3 φ7 w1)) (t.cast hlen6.symm) from hmv,
        h7, map_zero, finOfVec, Pi.zero_apply, mul_zero]
    have hdet0 : (φ7.mapMatrix (M_F.submatrix id (e10 ∘ Sum.inl))).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero 0 (fun j => hrow0 j)
    rw [← RingHom.map_det] at hdet0
    exact ((isUnit_iff_toZMod_ne_zero _).mp hA9_unit) hdet0
  let eV3 : Stage2.V 3 ℚ_[7] ≃ₗ[ℚ_[7]] (Fin 10 → ℚ_[7]) :=
    (finEquivV 3 ℚ_[7]).trans (LinearEquiv.funCongrLeft ℚ_[7] ℚ_[7] (finCongr hlen3.symm))
  have hhom_le_ker : (Stage2.homSpace 3 (R6 + Dpos)).map eV3.toLinearMap ≤
      LinearMap.ker (M_F.map φQ).mulVecLin := by
    rintro _ ⟨v, hv_mem, rfl⟩
    change M_F.map φQ *ᵥ eV3 v = 0
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hv_div : R6 + Dpos ≤ Stage2.divHom 3 v hv0 := hv_mem hv0
      have hv_sum : v = ∑ j : Fin 10, eV3 v j • Stage2.mapV 3 φQ (e3 j) := by
        ext m; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Stage2.mapV, e3, vecOfFin, eV3,
          LinearEquiv.trans_apply, finEquivV, LinearEquiv.funCongrLeft_apply, LinearEquiv.coe_mk,
          LinearMap.funLeft_apply, Pi.single_apply]
        rw [Finset.sum_eq_single ((Stage2.reducedMonEquivFin 3 m).cast hlen3)]
        · simp only [finCongr, Equiv.coe_fn_mk, Fin.cast_cast, Fin.cast_eq_self, ↓reduceIte, map_one, mul_one]
          change v m = finOfVec 3 v (Stage2.reducedMonEquivFin 3 m)
          simp [finOfVec]
        · intro j _ hne
          have hne' : Stage2.reducedMonEquivFin 3 m ≠ j.cast hlen3.symm := fun he => hne (Fin.ext (congrArg Fin.val he).symm)
          simp [hne']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      ext i
      by_cases hi : i.1 < 6
      · have hvw_ne : Stage2.mulV 3 3 v (Stage2.mapV 3 φQ w1) ≠ 0 := Stage2.mulV_ne_zero hv0 hw1_ne
        have hG_le_vw : Stage2.divHom 3 (Stage2.mapV 3 φQ G) hG_ne ≤
            Stage2.divHom 6 (Stage2.mulV 3 3 v (Stage2.mapV 3 φQ w1)) hvw_ne := by
          rw [Stage2.divHom_mulV 3 3 v _ hv0 hw1_ne hvw_ne, hR6_eq]
          exact add_le_add ((le_add_of_nonneg_right hDpos_nn).trans hv_div) (hw1_le hw1_ne)
        have hrr : Stage2.toFuncField 6 (Stage2.mulV 3 3 v (Stage2.mapV 3 φQ w1)) /
            Stage2.toFuncField 3 (Stage2.mapV 3 φQ G) ∈ Stage2.rrSpace (3 • Stage2.H_Z ℚ_[7]) := by
          intro h0 p
          have hu : Units.mk0 _ h0 = Stage2.toFuncFieldUnit 6 _ hvw_ne / Stage2.toFuncFieldUnit 3 _ hG_ne := by ext; rfl
          rw [hu, Stage2.ordAt_div]
          have hp := hG_le_vw p
          simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul] at hp ⊢
          dsimp only [φQ] at hp ⊢; omega
        obtain ⟨c1, hc1⟩ := Stage2.toFuncField_surj_rrSpace 3 hrr
        have hvw_eq : Stage2.mulV 3 3 v (Stage2.mapV 3 φQ w1) = Stage2.mulV 3 3 (Stage2.mapV 3 φQ G) c1 := by
          apply Stage2.toFuncField_injective 6
          have hG_ff : Stage2.toFuncField 3 (Stage2.mapV 3 φQ G) ≠ 0 := (Stage2.toFuncFieldUnit 3 _ hG_ne).ne_zero
          rw [Stage2.toFuncField_mulV 3 3 (Stage2.mapV 3 φQ G) c1, hc1, mul_div_cancel₀ _ hG_ff]
        have hrow_eq : (M_F.map φQ *ᵥ eV3 v) i =
            (C6_Z7.map φQ *ᵥ fun t : Fin 22 =>
              finOfVec 6 (Stage2.mulV 3 3 v (Stage2.mapV 3 φQ w1)) (t.cast hlen6.symm)) ⟨i.1, hi⟩ := by
          conv_rhs => rw [hv_sum, map_sum, LinearMap.sum_apply]
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_F, Matrix.of_apply, hi, ↓reduceDIte,
            map_sum, map_mul, Finset.sum_apply, map_smul, finOfVec]
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
          have hmv := congrFun (Stage2.mapV_mulV 3 3 φQ (e3 j) w1) ((Stage2.reducedMonEquivFin 6).symm (t.cast hlen6.symm))
          change (φQ (C6_Z7 ⟨i.1, hi⟩ t) * φQ (Stage2.mulV 3 3 (e3 j) w1 ((Stage2.reducedMonEquivFin 6).symm (t.cast hlen6.symm)))) * eV3 v j =
            φQ (C6_Z7 ⟨i.1, hi⟩ t) * (eV3 v j * Stage2.mulV 3 3 (Stage2.mapV 3 φQ (e3 j)) (Stage2.mapV 3 φQ w1) ((Stage2.reducedMonEquivFin 6).symm (t.cast hlen6.symm)))
          rw [← hmv]; change _ = φQ (C6_Z7 ⟨i.1, hi⟩ t) * (eV3 v j * φQ _); ring
        rw [hrow_eq, hvw_eq]; exact hC6_kill_G ⟨i.1, hi⟩ c1 hlen6
      · let r : Fin 3 := ⟨i.1 - 6, by omega⟩
        have hpos_v : 0 < Stage2.divHom 3 v hv0 (Stage2.ptPlace (diskParamPt (c.pos r) 0)) := by
          have h1 : 1 ≤ Dpos (Stage2.ptPlace (diskParamPt (c.pos r) 0)) := by
            have hs : Dpos (Stage2.ptPlace (diskParamPt (c.pos r) 0)) =
                ∑ s : Fin 3, (Finsupp.single (Stage2.ptPlace (diskParamPt (c.pos s) 0)) (1 : ℤ))
                  (Stage2.ptPlace (diskParamPt (c.pos r) 0)) := by simp [hDpos_def, Fin.sum_univ_three]
            rw [hs]; refine le_trans ?_ (Finset.single_le_sum (fun s _ => Finsupp.single_nonneg.mpr (by norm_num) _) (Finset.mem_univ r))
            rw [Finsupp.single_eq_same]
          have h2 := hv_div (Stage2.ptPlace (diskParamPt (c.pos r) 0))
          have h3 := hR6_nn (Stage2.ptPlace (diskParamPt (c.pos r) 0))
          simp only [Finsupp.add_apply, Finsupp.zero_apply] at h2 h3; omega
        have hev0 : Stage2.evalV 3 v ((diskParam (c.pos r) 0).1 : ℚ_[7]) ((diskParam (c.pos r) 0).2.1 : ℚ_[7])
            ((diskParam (c.pos r) 0).2.2 : ℚ_[7]) = 0 :=
          (Stage2.divHom_ptPlace_pos_iff 3 v hv0 _ _ _ (diskParam_coe_ne _ 0) (diskParam_coe_qfPoly _ 0)).mp hpos_v
        have hev_e3 : ∀ j : Fin 10, φQ (M_F i j) =
            Stage2.evalV 3 (Stage2.mapV 3 φQ (e3 j)) ((diskParam (c.pos r) 0).1 : ℚ_[7])
              ((diskParam (c.pos r) 0).2.1 : ℚ_[7]) ((diskParam (c.pos r) 0).2.2 : ℚ_[7]) := fun j => by
          have hm : M_F i j = Stage2.evalV 3 (e3 j) (diskParam (c.pos r) 0).1
              (diskParam (c.pos r) 0).2.1 (diskParam (c.pos r) 0).2.2 := by
            simp only [M_F, Matrix.of_apply, hi, ↓reduceDIte]; rfl
          rw [hm]; exact (Stage2.mapV_evalV 3 φQ (e3 j) _ _ _).symm
        rw [Pi.zero_apply, ← hev0]; conv_rhs => rw [hv_sum]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hev_e3, Stage2.evalV,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_congr rfl fun t _ => by ring
  have hdim_hom : 1 ≤ Module.finrank ℚ_[7] (Stage2.homSpace 3 (R6 + Dpos)) := by
    have hrr := Stage2.finrank_homSpace_ge 3 (by omega) (add_nonneg hR6_nn hDpos_nn)
    rw [map_add, hdeg_R6, hdeg_pos] at hrr
    exact Int.ofNat_le.mp (by omega : (1 : ℤ) ≤ _)
  have hdim_ker : 1 ≤ Module.finrank ℚ_[7] (LinearMap.ker (M_F.map φQ).mulVecLin) := by
    have h1 : Module.finrank ℚ_[7] ((Stage2.homSpace 3 (R6 + Dpos)).map eV3.toLinearMap) =
        Module.finrank ℚ_[7] (Stage2.homSpace 3 (R6 + Dpos)) :=
      LinearEquiv.finrank_map_eq eV3 _
    exact hdim_hom.trans (h1 ▸ Submodule.finrank_mono hhom_le_ker)
  let V_cert : Fin 1 → (Fin 10 → ZMod (7 ^ 5)) := fun _ j => (c.F5.getD j.1 0 : ZMod (7 ^ 5))
  have hV_ker5 : ∀ a : Fin 1, M_F.map φ5 *ᵥ V_cert a = 0 := by
    have hM5mod : ∀ a : ℕ, ((Nat.mod a M5 : ℕ) : ZMod (7 ^ 5)) = (a : ZMod (7 ^ 5)) := fun a => by
      rw [M5_eq_pow, natCast_mod_zmod]
    intro _; ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, V_cert, Pi.zero_apply, hMF_mod5]
    have hi_chk := beq_iff_eq.mp (List.all_eq_true.mp hMF_ker5 i.1 (List.mem_range.mpr i.2))
    have h := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hi_chk
    rw [hM5mod, list_foldl_range_zmod, Nat.cast_zero] at h
    simpa only [Nat.cast_mul] using h
  have hV_id5 : ∀ a b : Fin 1, V_cert a (e10 (Sum.inr b)) = if a = b then 1 else 0 := fun a b => by
    have hab : a = b := Subsingleton.elim a b; subst hab
    simp only [V_cert, e10, Equiv.coe_fn_mk, ↓reduceIte]
    have h := congrArg (fun x : ℕ => (x : ZMod (7 ^ 5))) hF5_9
    rwa [M5_eq_pow, natCast_mod_zmod, Nat.cast_one] at h
  obtain ⟨w_lift, _, hw_mod5, hw_span⟩ :=
    span_ker_lift_mod5 M_F id e10 hA9_unit hdim_ker V_cert hV_ker5 hV_id5
  let F : Stage2.V 3 ℤ_[7] := vecOfFin 3 fun i => w_lift 0 (i.cast hlen3)
  have hF_mod5 : ∀ i : Fin (Stage2.reducedMonList 3).length,
      φ5 (finOfVec 3 F i) = (c.F5.getD i.1 0 : ZMod (7 ^ 5)) := fun i => by
    simp only [F, finOfVec_vecOfFin]; exact hw_mod5 0 (i.cast hlen3)
  have hF7_eq : Stage2.mapV 3 φ7 F = vecOfFin 3 fun i => ((c.F5.getD i.1 0 : ℕ) : ZMod 7) := by
    ext t; simp only [Stage2.mapV, vecOfFin, ← hcast57]
    have h := hF_mod5 (Stage2.reducedMonEquivFin 3 t); simp only [finOfVec, Equiv.symm_apply_apply] at h; rw [h, map_natCast]
  have hF_ne : Stage2.mapV 3 φQ F ≠ 0 := fun h0 => by
    have h7 : Stage2.mapV 3 φ7 F = 0 := by
      ext t; simp only [Stage2.mapV, Pi.zero_apply]
      have hFt : F t = 0 := PadicInt.coe_eq_zero.mp (congrFun h0 t)
      rw [hFt, map_zero]
    have h1 := hF_c1; unfold evalDualZ7_3 at h1
    rw [← hF7_eq, h7, Stage2.mapV_zero, Stage2.evalV_zero] at h1; exact h1 rfl
  have hF_mem_hom : Stage2.mapV 3 φQ F ∈ Stage2.homSpace 3 (R6 + Dpos) := by
    have hle1 : Module.finrank ℚ_[7] (LinearMap.ker (M_F.map φQ).mulVecLin) ≤ 1 := by
      have h := finrank_ker_le_of_piv_inv M_F id e10 hA9_unit; omega
    have hker_eq : (Stage2.homSpace 3 (R6 + Dpos)).map eV3.toLinearMap =
        LinearMap.ker (M_F.map φQ).mulVecLin :=
      Submodule.eq_of_le_of_finrank_le hhom_le_ker
        (by rw [LinearEquiv.finrank_map_eq]; exact hle1.trans hdim_hom)
    have hFw_mem : eV3 (Stage2.mapV 3 φQ F) ∈ LinearMap.ker (M_F.map φQ).mulVecLin := by
      rw [← hw_span]; refine Submodule.subset_span ⟨0, ?_⟩
      ext j
      change (algebraMap ℤ_[7] ℚ_[7]) (w_lift 0 j) = finOfVec 3 (Stage2.mapV 3 φQ F) (j.cast hlen3.symm)
      simp only [F, finOfVec, Stage2.mapV, vecOfFin, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self]
      rfl
    rw [← hker_eq] at hFw_mem
    rcases hFw_mem with ⟨v, hv, hv_eq⟩; rwa [← eV3.injective hv_eq]
  exact ⟨F, hF_ne, hF_mod5, hF_mem_hom⟩

/-- **Generic Certified Cubic-Ratio Lifter (`vacant_cubic_relation`)**:
Lifts any verified `VacantCubicCert` to an exact `ℚ_[7]` divisor relation
`divFuncRaw (F / G) = ∑ pos - ∑ neg + tinyDiv [(B3 0, m 0, 0), (B3 1, m 1, 0), (B3 2, m 2, 0)]`
with `toZModPow 4 (m r) = ms r`! -/
theorem vacant_cubic_relation (c : VacantCubicCert)
    (hchk : c.check = true)
    (hdisj9 : ([c.pos 0, c.pos 1, c.pos 2, c.neg 0, c.neg 1, c.neg 2, c.B3 0, c.B3 1, c.B3 2] : List Disk11).Nodup)
    (G w1 : Stage2.V 3 ℤ_[7])
    (hG5 : ∀ i : Fin (Stage2.reducedMonList 3).length,
      PadicInt.toZModPow 5 (finOfVec 3 G i) = (c.G5.getD i.1 0 : ZMod (7 ^ 5)))
    (hw1_5 : ∀ i : Fin (Stage2.reducedMonList 3).length,
      PadicInt.toZModPow 5 (finOfVec 3 w1 i) = (c.w1_5.getD i.1 0 : ZMod (7 ^ 5)))
    (hG_neg : ∀ r : Fin 3, Stage2.evalV 3 G (diskParam (c.neg r) 0).1 (diskParam (c.neg r) 0).2.1 (diskParam (c.neg r) 0).2.2 = 0)
    (hG_B3 : ∀ r : Fin 3, Stage2.evalV 3 G (diskParam (c.B3 r) 0).1 (diskParam (c.B3 r) 0).2.1 (diskParam (c.B3 r) 0).2.2 = 0)
    (hw1_neg : ∀ r : Fin 3, Stage2.evalV 3 w1 (diskParam (c.neg r) 0).1 (diskParam (c.neg r) 0).2.1 (diskParam (c.neg r) 0).2.2 = 0)
    (hw1_B3 : ∀ r : Fin 3, Stage2.evalV 3 w1 (diskParam (c.B3 r) 0).1 (diskParam (c.B3 r) 0).2.1 (diskParam (c.B3 r) 0).2.2 = 0)
    (hG_c1 : ∀ r : Fin 3, (evalDualZ7_3 c.G5 (c.B3 r)).c1 ≠ 0)
    (hF_dual : ∀ r : Fin 3, (evalDualZ7_3 c.F5 (c.B3 r)).c0 = 0 ∧ (evalDualZ7_3 c.F5 (c.B3 r)).c1 ≠ 0)
    (hF_root : ∀ r : Fin 3, evalModSer5AtSevenMul (evalListModSer5 3 c.F5 (c.B3 r)) (c.ms r : ZMod (7 ^ 5)) = 0) :
    ∃ (F : Stage2.V 3 ℤ_[7])
      (hF_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F ≠ 0)
      (hG_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G ≠ 0)
      (m : Fin 3 → ℤ_[7]),
      (∀ i : Fin (Stage2.reducedMonList 3).length,
        PadicInt.toZModPow 5 (finOfVec 3 F i) = (c.F5.getD i.1 0 : ZMod (7 ^ 5))) ∧
      (∀ r : Fin 3, PadicInt.toZModPow 4 (m r) = (c.ms r : ZMod (7 ^ 4))) ∧
      Stage2.divFuncRaw
        (Stage2.toFuncFieldUnit 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F) hF_ne /
         Stage2.toFuncFieldUnit 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G) hG_ne) =
        (∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (c.pos r) 0)) (1 : ℤ)) -
        (∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (c.neg r) 0)) (1 : ℤ)) +
        tinyDiv [(c.B3 0, m 0, 0), (c.B3 1, m 1, 0), (c.B3 2, m 2, 0)] := by
  let φQ : ℤ_[7] →+* ℚ_[7] := algebraMap ℤ_[7] ℚ_[7]
  let φ5 : ℤ_[7] →+* ZMod (7 ^ 5) := PadicInt.toZModPow 5
  let φ7 : ℤ_[7] →+* ZMod 7 := PadicInt.toZMod
  let cast57 : ZMod (7 ^ 5) →+* ZMod 7 := ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
  have hcast57 : ∀ x : ℤ_[7], cast57 (φ5 x) = φ7 x := fun x => toZMod_comp_toZModPow 5 (by omega) x
  unfold VacantCubicCert.check at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hp10_len, hf6_len⟩, hp10_lt⟩, hf6_lt⟩, hp10_nodup⟩, hf6_disj⟩, _⟩, hF5_9⟩,
    ⟨⟨hA10_id, hC6_chk⟩, ⟨hA9_id, hMF_ker5⟩⟩⟩
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true, bne_iff_ne] at hp10_lt hf6_lt hp10_nodup hf6_disj
  obtain ⟨C6_Z7, hC6_kill_G, hC6_mod5⟩ :=
    vacant_build_C6 c hp10_len hf6_len hp10_lt hf6_lt hp10_nodup hf6_disj hA10_id hC6_chk G hG5
  have hG7_eq : Stage2.mapV 3 φ7 G = vecOfFin 3 fun i => ((c.G5.getD i.1 0 : ℕ) : ZMod 7) := by
    ext t; simp only [Stage2.mapV, vecOfFin, ← hcast57]
    have h := hG5 (Stage2.reducedMonEquivFin 3 t); simp only [finOfVec, Equiv.symm_apply_apply] at h; rw [h, map_natCast]
  have hG7_ne : Stage2.mapV 3 φ7 G ≠ 0 := fun h0 => by
    have h1 := hG_c1 0; unfold evalDualZ7_3 at h1
    rw [← hG7_eq, h0, Stage2.mapV_zero, Stage2.evalV_zero] at h1; exact h1 rfl
  have hG_ne : Stage2.mapV 3 φQ G ≠ 0 := fun h0 => hG7_ne (by
    ext t; simp [Stage2.mapV, PadicInt.coe_eq_zero.mp (congrFun h0 t)])
  let Dpos : Stage2.Div ℚ_[7] := ∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (c.pos r) 0)) (1 : ℤ)
  let Dneg : Stage2.Div ℚ_[7] := ∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (c.neg r) 0)) (1 : ℤ)
  let DB3 : Stage2.Div ℚ_[7] := ∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (c.B3 r) 0)) (1 : ℤ)
  have hnegB3_le : ∀ (Q_vec : Stage2.V 3 ℤ_[7]) (hQ_ne : Stage2.mapV 3 φQ Q_vec ≠ 0),
      (∀ r : Fin 3, Stage2.evalV 3 Q_vec (diskParam (c.neg r) 0).1 (diskParam (c.neg r) 0).2.1 (diskParam (c.neg r) 0).2.2 = 0) →
      (∀ r : Fin 3, Stage2.evalV 3 Q_vec (diskParam (c.B3 r) 0).1 (diskParam (c.B3 r) 0).2.1 (diskParam (c.B3 r) 0).2.2 = 0) →
      Dneg + DB3 ≤ Stage2.divHom 3 (Stage2.mapV 3 φQ Q_vec) hQ_ne := by
    intro Qv hQv_ne hvn hvb v
    have hsum6 : (Dneg + DB3) v =
        (∑ r : Fin 3, (Finsupp.single (Stage2.ptPlace (diskParamPt (c.neg r) 0)) (1 : ℤ)) v) +
        (∑ r : Fin 3, (Finsupp.single (Stage2.ptPlace (diskParamPt (c.B3 r) 0)) (1 : ℤ)) v) := by
      simp [Dneg, DB3, Fin.sum_univ_three]
    rw [hsum6]
    have hge1 : ∀ D : Disk11, Stage2.evalV 3 Qv (diskParam D 0).1 (diskParam D 0).2.1 (diskParam D 0).2.2 = 0 →
        1 ≤ Stage2.divHom 3 (Stage2.mapV 3 φQ Qv) hQv_ne (Stage2.ptPlace (diskParamPt D 0)) := fun D hv0 => by
      have hp : 0 < Stage2.divHom 3 (Stage2.mapV 3 φQ Qv) hQv_ne (Stage2.ptPlace (diskParamPt D 0)) := by
        rw [diskParamPt, Stage2.divHom_ptPlace_pos_iff]
        have h := congrArg φQ hv0; rwa [map_zero, Stage2.mapV_evalV] at h
      omega
    have hneg_eq : c.neg = ![c.neg 0, c.neg 1, c.neg 2] := by funext i; fin_cases i <;> rfl
    have hB3_eq : c.B3 = ![c.B3 0, c.B3 1, c.B3 2] := by funext i; fin_cases i <;> rfl
    rcases nodup9_facts hdisj9 with ⟨hnd_neg', hnd_B3', hnd_nb', _⟩
    have hnd_neg : Function.Injective c.neg := hneg_eq ▸ hnd_neg'
    have hnd_B3 : Function.Injective c.B3 := hB3_eq ▸ hnd_B3'
    have hnd_nb : ∀ a b : Fin 3, c.neg a ≠ c.B3 b := hneg_eq ▸ hB3_eq ▸ hnd_nb'
    by_cases hv1 : ∃ r : Fin 3, v = Stage2.ptPlace (diskParamPt (c.neg r) 0)
    · rcases hv1 with ⟨r, rfl⟩
      rw [Finset.sum_eq_single r (fun r' _ hne => Finsupp.single_eq_of_ne (fun h => hne (hnd_neg (ptPlace_diskParamPt_inj h).1.symm)))
          (fun h => absurd (Finset.mem_univ _) h),
        Finsupp.single_eq_same,
        Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun h => hnd_nb r b (ptPlace_diskParamPt_inj h).1), add_zero]
      exact hge1 (c.neg r) (hvn r)
    · push Not at hv1
      rw [Finset.sum_eq_zero fun r _ => Finsupp.single_eq_of_ne (hv1 r), zero_add]
      by_cases hv2 : ∃ r : Fin 3, v = Stage2.ptPlace (diskParamPt (c.B3 r) 0)
      · rcases hv2 with ⟨r, rfl⟩
        rw [Finset.sum_eq_single r (fun r' _ hne => Finsupp.single_eq_of_ne (fun h => hne (hnd_B3 (ptPlace_diskParamPt_inj h).1.symm)))
            (fun h => absurd (Finset.mem_univ _) h), Finsupp.single_eq_same]
        exact hge1 (c.B3 r) (hvb r)
      · push Not at hv2
        rw [Finset.sum_eq_zero fun r _ => Finsupp.single_eq_of_ne (hv2 r)]
        exact Stage2.divHom_nonneg 3 _ _ v
  let R6 : Stage2.Div ℚ_[7] := Stage2.divHom 3 (Stage2.mapV 3 φQ G) hG_ne - (Dneg + DB3)
  have hR6_nn : 0 ≤ R6 := sub_nonneg.mpr (hnegB3_le G hG_ne hG_neg hG_B3)
  have hDpos_nn : 0 ≤ Dpos := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr (by norm_num)
  have hdeg_R6 : Stage2.degDiv R6 = 6 := by
    simp only [R6, Dneg, DB3, map_sub, map_add, map_sum, Stage2.degDiv_divHom, Stage2.degDiv_single,
      Stage2.placeDeg_ptPlace, Finset.sum_const, Finset.card_fin]; norm_num
  have hdeg_pos : Stage2.degDiv Dpos = 3 := by
    simp only [Dpos, map_sum, Stage2.degDiv_single, Stage2.placeDeg_ptPlace, Finset.sum_const,
      Finset.card_fin]; norm_num
  obtain ⟨F, hF_ne, hF_mod5, hF_mem_hom⟩ :=
    vacant_build_MF c hF5_9 hA9_id hMF_ker5 G w1 hw1_5 C6_Z7 hC6_kill_G hC6_mod5 hG_ne
      R6 Dpos Dneg DB3 (by dsimp only [R6]; abel) hR6_nn hDpos_nn hdeg_R6 hdeg_pos rfl
      (fun hw1_ne => hnegB3_le w1 hw1_ne hw1_neg hw1_B3) (hF_dual 0).2
  have hF7_eq : Stage2.mapV 3 φ7 F = vecOfFin 3 fun i => ((c.F5.getD i.1 0 : ℕ) : ZMod 7) := by
    ext t; simp only [Stage2.mapV, vecOfFin, ← hcast57]
    have h := hF_mod5 (Stage2.reducedMonEquivFin 3 t); simp only [finOfVec, Equiv.symm_apply_apply] at h; rw [h, map_natCast]
  -- Hensel roots `m r` of `F` on `c.B3 r`!
  have hex_m : ∀ r : Fin 3, ∃ mr : ℤ_[7],
      Stage2.evalV 3 F (diskParam (c.B3 r) mr).1 (diskParam (c.B3 r) mr).2.1 (diskParam (c.B3 r) mr).2.2 = 0 ∧
      PadicInt.toZModPow 4 mr = (c.ms r : ZMod (7 ^ 4)) := by
    intro r
    have hdual : toDualZ7 (evalV_PS 3 F (c.B3 r)) = evalDualZ7_3 c.F5 (c.B3 r) := by
      rw [toDualZ7_evalV_PS, hF7_eq]; rfl
    have h0dvd : (7 : ℤ_[7]) ∣ PowerSeries.coeff 0 (evalV_PS 3 F (c.B3 r)) :=
      (toZMod_eq_zero_iff_dvd_seven _).mp (by rw [← toDualZ7_c0, hdual]; exact (hF_dual r).1)
    have h1ne : PadicInt.toZMod (PowerSeries.coeff 1 (evalV_PS 3 F (c.B3 r))) ≠ 0 := by
      rw [← toDualZ7_c1, hdual]; exact (hF_dual r).2
    obtain ⟨mr, hmr, _⟩ := powerSeries_hensel_unique_root (evalV_PS 3 F (c.B3 r)) h0dvd h1ne
    have hF5_vec : Stage2.mapV 3 φ5 F = vecOfFin 3 fun i => (c.F5.getD i.1 0 : ZMod (7 ^ 5)) := by
      ext t; simp only [Stage2.mapV, vecOfFin]
      simpa only [finOfVec, Equiv.symm_apply_apply] using hF_mod5 (Stage2.reducedMonEquivFin 3 t)
    have hm0 : PadicInt.toZModPow 5 (evalPS (7 * (c.ms r : ℤ_[7])) (dvd_mul_right 7 _) (evalV_PS 3 F (c.B3 r))) = 0 := by
      rw [toZModPow5_evalPS_seven_mul, toModSer5_evalV_PS, hF5_vec, map_natCast]; exact hF_root r
    have hmod4 := powerSeries_hensel_root_toZModPow4 (evalV_PS 3 F (c.B3 r)) h1ne hmr hm0
    rw [evalPS_evalV_PS] at hmr
    exact ⟨mr, hmr, by simpa [map_natCast] using hmod4⟩
  choose m hm_van hm_4 using hex_m
  -- Show `R6 + Dpos` vanishes at all 3 points `diskParamPt (c.B3 r) (m r)` (by `redDiv7 R6 (diskPt7 (B3 r)) = 0`!)
  let S3 : Stage2.Div ℚ_[7] := ∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (c.B3 r) (m r))) (1 : ℤ)
  have hS3_disj_R6 : ∀ r : Fin 3, R6 (Stage2.ptPlace (diskParamPt (c.B3 r) (m r))) = 0 := by
    intro r
    -- `divHom 3 G_7 (ptPlace (diskPt7 (B3 r))) ≤ 1` from `hG_c1 r`!
    have hG_red1 : redDiv7 (Stage2.divHom 3 (Stage2.mapV 3 φQ G) hG_ne) (Stage2.ptPlace (diskPt7 (c.B3 r))) ≤ 1 := by
      change Stage2.specDiv ℤ_[7] PadicInt.toZMod (Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G) hG_ne)
        (Stage2.ptPlace (diskPt7 (c.B3 r))) ≤ 1
      rw [Stage2.specDiv_divHom_primitive (R := ℤ_[7]) PadicInt.toZMod G hG7_ne]
      let g7 := Stage2.mapV 3 φ7 G
      let powV1 := diskPowV17 (c.B3 r) 3
      have hpow_ev := diskPowV17_ev_ne_zero (c.B3 r) 3
      have hpow_ne : powV1 ≠ 0 := fun h0 => hpow_ev (by dsimp only [powV1] at h0; rw [h0, Stage2.evalV_zero])
      have hpow_Q : Stage2.divHom 3 powV1 hpow_ne (Stage2.ptPlace (diskPt7 (c.B3 r))) = 0 := by
        have hnn := Stage2.divHom_nonneg 3 powV1 hpow_ne (Stage2.ptPlace (diskPt7 (c.B3 r)))
        simp only [Finsupp.zero_apply] at hnn
        have hnot := (Stage2.divHom_ptPlace_pos_iff 3 powV1 hpow_ne _ _ _ (diskF7Pt_ne _) (diskF7Pt_qfPoly _)).not.mpr hpow_ev
        change ¬ (0 < Stage2.divHom 3 powV1 hpow_ne (Stage2.ptPlace (diskPt7 (c.B3 r)))) at hnot; omega
      let u : (Stage2.QfFuncField (ZMod 7))ˣ := Stage2.toFuncFieldUnit 3 g7 hG7_ne / Stage2.toFuncFieldUnit 3 powV1 hpow_ne
      have hu_ord : Stage2.ordAt (Stage2.ptPlace (diskPt7 (c.B3 r))) u = Stage2.divHom 3 g7 hG7_ne (Stage2.ptPlace (diskPt7 (c.B3 r))) := by
        have h1 : Stage2.divHom 3 g7 hG7_ne (Stage2.ptPlace (diskPt7 (c.B3 r))) -
            Stage2.divHom 3 powV1 hpow_ne (Stage2.ptPlace (diskPt7 (c.B3 r))) = Stage2.ordAt (Stage2.ptPlace (diskPt7 (c.B3 r))) u := by
          simp [u, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div]
        rw [hpow_Q, sub_zero] at h1; exact h1.symm
      let map7 : PowerSeries ℤ_[7] →+* PowerSeries (ZMod 7) := PowerSeries.map PadicInt.toZMod
      let ofPS7 : PowerSeries (ZMod 7) →+* LaurentSeries (ZMod 7) := HahnSeries.ofPowerSeries ℤ (ZMod 7)
      have hz_ne : ofPS7 (map7 (diskSpec (c.B3 r)).zPS) ≠ 0 := fun h0 =>
        disk_yz_not_proportional_mod7 (c.B3 r) 0 1 (Or.inr one_ne_zero)
          (by have hz0 : map7 (diskSpec (c.B3 r)).zPS = 0 := ofPS_injective (by rwa [map_zero]); simp [map7] at hz0; simp [hz0])
      have hu_emb : diskEmbF7 (c.B3 r) u.val = ofPS7 (map7 (evalV_PS 3 G (c.B3 r))) := by
        change diskEmbF7 (c.B3 r) (Stage2.toFuncField 3 g7 / Stage2.toFuncField 3 powV1) = _
        rw [map_div₀, diskEmbF7_toFuncField _ 3 g7, diskEmbF7_toFuncField _ 3 powV1,
          div_div_div_cancel_right₀ (pow_ne_zero 3 hz_ne), diskPowV17_ps _ 3, map_one, div_one]
        congr 1; unfold evalV_PS; rw [Stage2.mapV_evalV 3 map7]; congr 1; ext t; simp [g7, map7, Stage2.mapV, PowerSeries.map_C]; rfl
      have hc1 : (ofPS7 (map7 (evalV_PS 3 G (c.B3 r)))).coeff (1 : ℕ) ≠ 0 := by
        rw [ofPS_coeff_nat, PowerSeries.coeff_map, ← toDualZ7_c1, toDualZ7_evalV_PS, hG7_eq]; exact hG_c1 r
      rw [← hu_ord, ordAt_eq_diskEmbF7_order (c.B3 r) u, hu_emb]
      exact HahnSeries.order_le_of_coeff_ne_zero hc1
    have hR6_red0 : redDiv7 R6 (Stage2.ptPlace (diskPt7 (c.B3 r))) = 0 := by
      have hnn := redDiv7_nonneg hR6_nn (Stage2.ptPlace (diskPt7 (c.B3 r)))
      simp only [Finsupp.zero_apply] at hnn
      have h1 : redDiv7 (Dneg + DB3) (Stage2.ptPlace (diskPt7 (c.B3 r))) ≥ 1 := by
        rw [map_add, Finsupp.add_apply]
        have hDneg_nn : 0 ≤ Dneg := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr (by norm_num)
        have hnn1 : 0 ≤ redDiv7 Dneg (Stage2.ptPlace (diskPt7 (c.B3 r))) := redDiv7_nonneg hDneg_nn _
        have hb : redDiv7 DB3 (Stage2.ptPlace (diskPt7 (c.B3 r))) ≥ 1 := by
          have hs : redDiv7 DB3 = ∑ s : Fin 3, Finsupp.single (Stage2.ptPlace (diskPt7 (c.B3 s))) (1 : ℤ) := by
            simp [DB3, map_sum, redDiv7_ptPlace, redPt7_diskParamPt]
          rw [hs]; have hsum : (∑ s : Fin 3, Finsupp.single (Stage2.ptPlace (diskPt7 (c.B3 s))) (1 : ℤ))
              (Stage2.ptPlace (diskPt7 (c.B3 r))) = ∑ s : Fin 3, (Finsupp.single (Stage2.ptPlace (diskPt7 (c.B3 s))) (1 : ℤ))
              (Stage2.ptPlace (diskPt7 (c.B3 r))) := by simp [Fin.sum_univ_three]
          rw [hsum]; refine le_trans ?_ (Finset.single_le_sum (fun s _ => Finsupp.single_nonneg.mpr (by norm_num) _) (Finset.mem_univ r))
          rw [Finsupp.single_eq_same]
        omega
      have hsub : redDiv7 R6 (Stage2.ptPlace (diskPt7 (c.B3 r))) =
          redDiv7 (Stage2.divHom 3 (Stage2.mapV 3 φQ G) hG_ne) (Stage2.ptPlace (diskPt7 (c.B3 r))) -
          redDiv7 (Dneg + DB3) (Stage2.ptPlace (diskPt7 (c.B3 r))) := by simp [R6, map_sub]
      omega
    by_contra hne
    have hle1 : Finsupp.single (Stage2.ptPlace (diskParamPt (c.B3 r) (m r))) (1 : ℤ) ≤ R6 := by
      intro u; by_cases hu : u = Stage2.ptPlace (diskParamPt (c.B3 r) (m r))
      · subst hu; rw [Finsupp.single_eq_same]; have hRu := hR6_nn (Stage2.ptPlace (diskParamPt (c.B3 r) (m r)))
        simp only [Finsupp.zero_apply] at hRu; omega
      · rw [Finsupp.single_eq_of_ne hu]; exact hR6_nn u
    have hred_nn := redDiv7_nonneg (sub_nonneg.mpr hle1) (Stage2.ptPlace (diskPt7 (c.B3 r)))
    rw [map_sub, Finsupp.sub_apply, redDiv7_ptPlace, redPt7_diskParamPt, Finsupp.single_eq_same, hR6_red0] at hred_nn
    simp only [Finsupp.zero_apply] at hred_nn; omega
  have hF_eq : Stage2.divHom 3 (Stage2.mapV 3 φQ F) hF_ne = R6 + Dpos + S3 := by
    have hle : R6 + Dpos + S3 ≤ Stage2.divHom 3 (Stage2.mapV 3 φQ F) hF_ne := by
      have hpos_eq : c.pos = ![c.pos 0, c.pos 1, c.pos 2] := by funext i; fin_cases i <;> rfl
      have hB3_eq : c.B3 = ![c.B3 0, c.B3 1, c.B3 2] := by funext i; fin_cases i <;> rfl
      rcases nodup9_facts hdisj9 with ⟨_, hnd_B3', _, hnd_pB'⟩
      have hnd_pB : ∀ a b : Fin 3, c.pos a ≠ c.B3 b := hpos_eq ▸ hB3_eq ▸ hnd_pB'
      have hnd_B3 : Function.Injective c.B3 := hB3_eq ▸ hnd_B3'
      intro v
      have hS3v : S3 v = ∑ r : Fin 3, (Finsupp.single (Stage2.ptPlace (diskParamPt (c.B3 r) (m r))) (1 : ℤ)) v := by
        simp [S3, Fin.sum_univ_three]
      by_cases hv : ∃ r : Fin 3, v = Stage2.ptPlace (diskParamPt (c.B3 r) (m r))
      · rcases hv with ⟨r, rfl⟩
        have hpos0 : Dpos (Stage2.ptPlace (diskParamPt (c.B3 r) (m r))) = 0 := by
          simp only [Dpos, Fin.sum_univ_three, Finsupp.add_apply]
          rw [Finsupp.single_eq_of_ne (fun h => hnd_pB 0 r (ptPlace_diskParamPt_inj h).1.symm),
              Finsupp.single_eq_of_ne (fun h => hnd_pB 1 r (ptPlace_diskParamPt_inj h).1.symm),
              Finsupp.single_eq_of_ne (fun h => hnd_pB 2 r (ptPlace_diskParamPt_inj h).1.symm)]; simp
        have hS1 : S3 (Stage2.ptPlace (diskParamPt (c.B3 r) (m r))) = 1 := by
          rw [hS3v, Finset.sum_eq_single r
            (fun r' _ hne => Finsupp.single_eq_of_ne (fun h => hne (hnd_B3 (ptPlace_diskParamPt_inj h).1.symm)))
            (fun h => absurd (Finset.mem_univ _) h), Finsupp.single_eq_same]
        simp only [Finsupp.add_apply, hS3_disj_R6 r, hpos0, hS1, zero_add]
        have hposF : 0 < Stage2.divHom 3 (Stage2.mapV 3 φQ F) hF_ne (Stage2.ptPlace (diskParamPt (c.B3 r) (m r))) := by
          rw [diskParamPt, Stage2.divHom_ptPlace_pos_iff]
          have h := congrArg φQ (hm_van r); rwa [map_zero, Stage2.mapV_evalV] at h
        omega
      · push Not at hv
        have hS0 : S3 v = 0 := by rw [hS3v]; exact Finset.sum_eq_zero fun r _ => Finsupp.single_eq_of_ne (hv r)
        simp only [Finsupp.add_apply, hS0, add_zero]
        exact hF_mem_hom hF_ne v
    have hdegS3 : Stage2.degDiv S3 = 3 := by
      simp only [S3, map_sum, Stage2.degDiv_single, Stage2.placeDeg_ptPlace, Finset.sum_const,
        Finset.card_fin]; norm_num
    have hdeg0 : Stage2.degDiv (Stage2.divHom 3 (Stage2.mapV 3 φQ F) hF_ne - (R6 + Dpos + S3)) = 0 := by
      rw [map_sub, map_add, map_add, Stage2.degDiv_divHom, hdeg_R6, hdeg_pos, hdegS3]; norm_num
    exact sub_eq_zero.mp (Stage2.eq_of_le_of_degDiv_eq (sub_nonneg.mpr hle) (by rw [map_zero, hdeg0])).symm
  refine ⟨F, hF_ne, hG_ne, m, hF_mod5, hm_4, ?_⟩
  have hsub : Stage2.divFuncRaw
      (Stage2.toFuncFieldUnit 3 (Stage2.mapV 3 φQ F) hF_ne / Stage2.toFuncFieldUnit 3 (Stage2.mapV 3 φQ G) hG_ne) =
      Stage2.divHom 3 (Stage2.mapV 3 φQ F) hF_ne - Stage2.divHom 3 (Stage2.mapV 3 φQ G) hG_ne := by
    ext v; simp [Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div]
  have hG_eq : Stage2.divHom 3 (Stage2.mapV 3 φQ G) hG_ne = R6 + Dneg + DB3 := by dsimp only [R6]; abel
  have htiny : S3 - DB3 = tinyDiv [(c.B3 0, m 0, 0), (c.B3 1, m 1, 0), (c.B3 2, m 2, 0)] := by
    simp [S3, DB3, tinyDiv, Fin.sum_univ_three]; abel
  rw [hsub, hF_eq, hG_eq, ← htiny]; abel

/-- Deduce `aCoordsQ7` linear relation from any `vacant_cubic_relation` witness. -/
theorem aCoordsQ7_of_vacant_cubic (pos neg B3 : Fin 3 → Disk11) (m : Fin 3 → ℤ_[7])
    (u : (Stage2.QfFuncField ℚ_[7])ˣ)
    (hdiv : Stage2.divFuncRaw u =
      (∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (pos r) 0)) (1 : ℤ)) -
      (∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (neg r) 0)) (1 : ℤ)) +
      tinyDiv [(B3 0, m 0, 0), (B3 1, m 1, 0), (B3 2, m 2, 0)]) :
    (∑ r : Fin 3, aCoordsQ7 (Stage2.jEmb (diskParamPt (pos r) 0))) -
    (∑ r : Fin 3, aCoordsQ7 (Stage2.jEmb (diskParamPt (neg r) 0))) =
      -(∑ r : Fin 3, aCoordsQ7 (Stage2.jEmb (diskParamPt (B3 r) (m r)) - Stage2.jEmb (diskParamPt (B3 r) 0))) := by
  have hpic0 :
      (∑ r : Fin 3, Stage2.jEmb (diskParamPt (pos r) 0)) -
      (∑ r : Fin 3, Stage2.jEmb (diskParamPt (neg r) 0)) +
      (∑ r : Fin 3, (Stage2.jEmb (diskParamPt (B3 r) (m r)) - Stage2.jEmb (diskParamPt (B3 r) 0))) = 0 := by
    have hmk : (∑ r : Fin 3, Stage2.jEmb (diskParamPt (pos r) 0)) -
        (∑ r : Fin 3, Stage2.jEmb (diskParamPt (neg r) 0)) +
        (∑ r : Fin 3, (Stage2.jEmb (diskParamPt (B3 r) (m r)) - Stage2.jEmb (diskParamPt (B3 r) 0))) =
        Stage2.mkPic0 (Stage2.divFuncRaw u) (Stage2.degDiv_divFuncRaw u) := by
      simp only [Fin.sum_univ_three, Stage2.jEmb]
      rw [← Stage2.mkPic0_sub, ← Stage2.mkPic0_sub, ← Stage2.mkPic0_sub,
        ← Stage2.mkPic0_add, ← Stage2.mkPic0_add, ← Stage2.mkPic0_add, ← Stage2.mkPic0_add,
        ← Stage2.mkPic0_add, ← Stage2.mkPic0_add, ← Stage2.mkPic0_sub, ← Stage2.mkPic0_add]
      refine mkPic0_congr ?_ _ _
      rw [hdiv]; simp [tinyDiv, Fin.sum_univ_three]; abel
    rw [hmk, Stage2.mkPic0_eq_zero_iff]; exact ⟨u, rfl⟩
  have ha := congrArg aCoordsQ7 hpic0
  rw [map_add, map_sub, map_sum, map_sum, map_sum, map_zero] at ha
  exact eq_neg_of_add_eq_zero_left ha

/-! ## Section 4: Concrete Vacant-Disk Certificates (`V2`, `V0`, `V3`) and `aCoordsQ7` mod `7^4` -/

private noncomputable def v3Int (L : List ℤ) : Stage2.V 3 ℤ_[7] :=
  vecOfFin 3 fun i => ((L.getD i.1 0 : ℤ) : ℤ_[7])

private lemma evalV_v3Int (L : List ℤ) (x y z : ℤ_[7]) :
    Stage2.evalV 3 (v3Int L) x y z =
      (L.getD 0 0 : ℤ_[7]) * x ^ 3 + (L.getD 1 0 : ℤ_[7]) * x ^ 2 * y +
      (L.getD 2 0 : ℤ_[7]) * x ^ 2 * z + (L.getD 3 0 : ℤ_[7]) * x * y ^ 2 +
      (L.getD 4 0 : ℤ_[7]) * x * y * z + (L.getD 5 0 : ℤ_[7]) * x * z ^ 2 +
      (L.getD 6 0 : ℤ_[7]) * y ^ 3 + (L.getD 7 0 : ℤ_[7]) * y ^ 2 * z +
      (L.getD 8 0 : ℤ_[7]) * y * z ^ 2 + (L.getD 9 0 : ℤ_[7]) * z ^ 3 := by
  have h10 : (Stage2.reducedMonList 3).length = 10 := by decide
  rw [Stage2.evalV]
  rw [← Equiv.sum_comp (Stage2.reducedMonEquivFin 3).symm]
  have hsum := Fintype.sum_equiv (finCongr h10)
    (fun i : Fin (Stage2.reducedMonList 3).length =>
      v3Int L ((Stage2.reducedMonEquivFin 3).symm i) *
        x ^ ((Stage2.reducedMonEquivFin 3).symm i).1.1 *
        y ^ ((Stage2.reducedMonEquivFin 3).symm i).1.2.1 *
        z ^ ((Stage2.reducedMonEquivFin 3).symm i).1.2.2)
    (fun i : Fin 10 =>
      (L.getD i.1 0 : ℤ_[7]) *
        x ^ ((Stage2.reducedMonList 3).getD i.1 (0, 0, 0)).1 *
        y ^ ((Stage2.reducedMonList 3).getD i.1 (0, 0, 0)).2.1 *
        z ^ ((Stage2.reducedMonList 3).getD i.1 (0, 0, 0)).2.2)
    (fun i => by
      simp only [v3Int, vecOfFin, Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast, reducedMonEquivFin_symm_val]
      have hgd : (Stage2.reducedMonList 3).getD i.1 (0, 0, 0) = (Stage2.reducedMonList 3).get i := by
        simp [List.getD_eq_getElem?_getD]
      rw [hgd])
  rw [hsum]
  have hmons : Stage2.reducedMonList 3 =
      [(3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1),
       (1, 0, 2), (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3)] := by decide
  rw [hmons, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.val_zero, Fin.val_succ, Nat.reduceAdd, List.getD_cons_zero, List.getD_cons_succ]; ring

private lemma evalV3_add (g1 g2 : Stage2.V 3 ℤ_[7]) (x y z : ℤ_[7]) :
    Stage2.evalV 3 (g1 + g2) x y z = Stage2.evalV 3 g1 x y z + Stage2.evalV 3 g2 x y z := by
  simp only [Stage2.evalV, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma evalV3_sub (g1 g2 : Stage2.V 3 ℤ_[7]) (x y z : ℤ_[7]) :
    Stage2.evalV 3 (g1 - g2) x y z = Stage2.evalV 3 g1 x y z - Stage2.evalV 3 g2 x y z := by
  simp only [Stage2.evalV, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma evalV3_smul (c : ℤ_[7]) (g : Stage2.V 3 ℤ_[7]) (x y z : ℤ_[7]) :
    Stage2.evalV 3 (c • g) x y z = c * Stage2.evalV 3 g x y z := by
  simp only [Stage2.evalV, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

private lemma diskParam_zero_coords (Q : Disk11) :
    (diskParam Q 0).1 = (diskSpec Q).x0 ∧
    (diskParam Q 0).2.1 = (diskSpec Q).y0 ∧
    (diskParam Q 0).2.2 = (diskSpec Q).z0 := by
  have hev0 : ∀ f : PowerSeries ℤ_[7],
      evalPS (7 * (0 : ℤ_[7])) (dvd_mul_right 7 0) f = PowerSeries.coeff 0 f := fun f => by
    change evalPSFun (7 * 0) f = _; rw [mul_zero, evalPSFun_zero_arg, PowerSeries.coeff_zero_eq_constantCoeff]
  exact ⟨by change evalPS (7 * 0) _ _ = _; rw [hev0, (diskSpec Q).coeff0_coords.1],
         by change evalPS (7 * 0) _ _ = _; rw [hev0, (diskSpec Q).coeff0_coords.2.1],
         by change evalPS (7 * 0) _ _ = _; rw [hev0, (diskSpec Q).coeff0_coords.2.2]⟩

private lemma evalV_det2_zero (g1 g2 : Stage2.V 3 ℤ_[7]) (Q : Disk11) :
    let p := diskParam Q 0
    Stage2.evalV 3 (Stage2.evalV 3 g2 p.1 p.2.1 p.2.2 • g1 - Stage2.evalV 3 g1 p.1 p.2.1 p.2.2 • g2)
      p.1 p.2.1 p.2.2 = 0 := by
  intro p; rw [evalV3_sub, evalV3_smul, evalV3_smul]; ring

private lemma evalV_det2_of_zero (g1 g2 : Stage2.V 3 ℤ_[7]) (c1 c2 : ℤ_[7]) (x y z : ℤ_[7])
    (h1 : Stage2.evalV 3 g1 x y z = 0) (h2 : Stage2.evalV 3 g2 x y z = 0) :
    Stage2.evalV 3 (c1 • g1 - c2 • g2) x y z = 0 := by
  rw [evalV3_sub, evalV3_smul, evalV3_smul, h1, h2]; ring

private lemma evalV_det3_zero_1 (g1 g2 g3 : Stage2.V 3 ℤ_[7]) (Q1 Q2 : Disk11) :
    let p1 := diskParam Q1 0; let p2 := diskParam Q2 0
    let a1 := Stage2.evalV 3 g1 p1.1 p1.2.1 p1.2.2; let b1 := Stage2.evalV 3 g2 p1.1 p1.2.1 p1.2.2; let c1 := Stage2.evalV 3 g3 p1.1 p1.2.1 p1.2.2
    let a2 := Stage2.evalV 3 g1 p2.1 p2.2.1 p2.2.2; let b2 := Stage2.evalV 3 g2 p2.1 p2.2.1 p2.2.2; let c2 := Stage2.evalV 3 g3 p2.1 p2.2.1 p2.2.2
    Stage2.evalV 3 ((b1 * c2 - c1 * b2) • g1 + (c1 * a2 - a1 * c2) • g2 + (a1 * b2 - b1 * a2) • g3)
      p1.1 p1.2.1 p1.2.2 = 0 := by
  intro p1 p2 a1 b1 c1 a2 b2 c2
  rw [evalV3_add, evalV3_add, evalV3_smul, evalV3_smul, evalV3_smul]; ring

private lemma evalV_det3_zero_2 (g1 g2 g3 : Stage2.V 3 ℤ_[7]) (Q1 Q2 : Disk11) :
    let p1 := diskParam Q1 0; let p2 := diskParam Q2 0
    let a1 := Stage2.evalV 3 g1 p1.1 p1.2.1 p1.2.2; let b1 := Stage2.evalV 3 g2 p1.1 p1.2.1 p1.2.2; let c1 := Stage2.evalV 3 g3 p1.1 p1.2.1 p1.2.2
    let a2 := Stage2.evalV 3 g1 p2.1 p2.2.1 p2.2.2; let b2 := Stage2.evalV 3 g2 p2.1 p2.2.1 p2.2.2; let c2 := Stage2.evalV 3 g3 p2.1 p2.2.1 p2.2.2
    Stage2.evalV 3 ((b1 * c2 - c1 * b2) • g1 + (c1 * a2 - a1 * c2) • g2 + (a1 * b2 - b1 * a2) • g3)
      p2.1 p2.2.1 p2.2.2 = 0 := by
  intro p1 p2 a1 b1 c1 a2 b2 c2
  rw [evalV3_add, evalV3_add, evalV3_smul, evalV3_smul, evalV3_smul]; ring

private lemma evalV_det3_of_zero (g1 g2 g3 : Stage2.V 3 ℤ_[7]) (k1 k2 k3 x y z : ℤ_[7])
    (h1 : Stage2.evalV 3 g1 x y z = 0) (h2 : Stage2.evalV 3 g2 x y z = 0) (h3 : Stage2.evalV 3 g3 x y z = 0) :
    Stage2.evalV 3 (k1 • g1 + k2 • g2 + k3 • g3) x y z = 0 := by
  rw [evalV3_add, evalV3_add, evalV3_smul, evalV3_smul, evalV3_smul, h1, h2, h3]; ring

/-- Verified certificate for `V2`. -/
def certV2 : VacantCubicCert where
  pos := ![.V2, .P5, .P0]
  neg := ![.P1, .P3, .P4]
  B3 := ![.P2, .P6, .V0]
  G5 := [3110, 7475, 9132, 6222, 13899, 4565, 0, 6018, 0, 0]
  w1_5 := [3110, 15152, 9132, 15352, 3110, 4565, 0, 0, 0, 0]
  piv10 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10]
  free6 := [11, 12, 13, 16, 17, 18]
  inv10_7 := [
    [4, 2, 6, 3, 2, 4, 2, 4, 0, 2], [0, 4, 4, 5, 6, 6, 0, 0, 4, 3],
    [0, 0, 4, 0, 0, 2, 6, 2, 4, 2], [0, 0, 3, 4, 5, 4, 2, 1, 2, 3],
    [0, 0, 0, 0, 5, 1, 2, 1, 0, 2], [0, 0, 5, 2, 4, 6, 1, 4, 6, 6],
    [0, 0, 3, 4, 5, 4, 5, 6, 2, 3], [0, 0, 5, 2, 6, 5, 6, 0, 4, 4],
    [0, 0, 2, 5, 1, 6, 1, 3, 0, 2], [0, 0, 4, 3, 0, 1, 4, 1, 0, 0]]
  C6_5 := [
    [4676, 13818, 5191, 13038, 8363, 15510, 9276, 14859, 12086, 0, 10690, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2092, 11265, 7699, 7016, 16123, 8707, 2023, 14162, 7542, 0, 16720, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [7389, 12358, 10899, 15201, 1116, 14098, 1208, 9970, 2679, 0, 6122, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [2671, 8589, 7614, 15376, 14074, 16025, 9383, 12290, 11503, 0, 10774, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [2625, 5111, 16757, 16185, 610, 11466, 12929, 6007, 11282, 0, 3099, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [9031, 2984, 11217, 552, 3132, 9027, 13507, 16356, 11691, 0, 1294, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]
  F5 := [0, 14298, 15550, 5424, 14780, 14224, 8565, 7355, 4911, 1]
  inv9_7 := [
    [0, 0, 0, 0, 0, 0, 0, 0, 1], [6, 2, 0, 6, 6, 4, 5, 1, 4], [6, 6, 4, 0, 4, 4, 2, 0, 4],
    [2, 2, 6, 0, 5, 0, 1, 3, 6], [5, 5, 6, 4, 6, 1, 3, 0, 5], [3, 5, 2, 1, 0, 1, 5, 6, 6],
    [4, 2, 2, 0, 1, 1, 3, 6, 0], [6, 5, 0, 6, 0, 4, 6, 1, 1], [2, 2, 4, 4, 3, 3, 3, 2, 2]]
  ms := ![1691, 1292, 1370]

/-- Verified certificate for `V0`. -/
def certV0 : VacantCubicCert where
  pos := ![.V0, .P3, .P0]
  neg := ![.P4, .P6, .V2]
  B3 := ![.P1, .P5, .V3]
  G5 := [6605, 16307, 14183, 2599, 500, 920, 0, 9307, 0, 0]
  w1_5 := [8328, 16307, 13541, 6817, 500, 4928, 0, 0, 0, 0]
  piv10 := [0, 1, 2, 3, 4, 5, 6, 7, 9, 12]
  free6 := [8, 10, 11, 13, 16, 17]
  inv10_7 := [
    [2, 5, 6, 5, 6, 1, 0, 6, 4, 3], [0, 2, 4, 1, 6, 6, 2, 2, 5, 1],
    [0, 0, 6, 3, 2, 2, 2, 0, 4, 2], [0, 0, 3, 4, 4, 0, 1, 0, 2, 4],
    [0, 0, 3, 4, 2, 0, 1, 2, 4, 6], [0, 0, 3, 4, 0, 6, 3, 6, 2, 0],
    [0, 0, 4, 3, 0, 2, 4, 0, 1, 6], [0, 0, 1, 6, 0, 2, 1, 2, 0, 3],
    [0, 0, 4, 3, 2, 4, 2, 0, 1, 1], [0, 0, 4, 3, 0, 6, 4, 3, 5, 0]]
  C6_5 := [
    [2921, 15583, 12504, 11165, 4293, 6866, 6822, 1741, 1, 588, 0, 0, 14497, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [10127, 10011, 13136, 15175, 15587, 11797, 7142, 9882, 0, 13993, 1, 0, 12159, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1794, 9940, 1498, 12865, 11603, 15837, 325, 12010, 0, 6718, 0, 1, 13748, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [14752, 10380, 13000, 4420, 8549, 16095, 6328, 8478, 0, 14661, 0, 0, 15411, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [12705, 9589, 3961, 2075, 7752, 6302, 13977, 3265, 0, 4045, 0, 0, 1832, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [6983, 1767, 10924, 15605, 11047, 6156, 13238, 6091, 0, 14829, 0, 0, 12169, 0, 0, 0, 0, 1, 0, 0, 0, 0]]
  F5 := [0, 8689, 4566, 9190, 2435, 12240, 4795, 4197, 5532, 1]
  inv9_7 := [
    [0, 0, 0, 0, 0, 0, 0, 0, 1], [5, 0, 3, 1, 2, 3, 1, 4, 6], [0, 0, 0, 0, 0, 0, 3, 2, 2],
    [1, 4, 2, 6, 4, 3, 3, 6, 3], [1, 4, 1, 1, 6, 3, 5, 5, 5], [0, 0, 0, 0, 0, 0, 4, 6, 4],
    [5, 5, 6, 5, 2, 5, 5, 2, 5], [1, 2, 3, 3, 6, 2, 2, 2, 2], [1, 4, 1, 5, 5, 3, 3, 1, 2]]
  ms := ![541, 1968, 2391]

/-- Verified certificate for `V3`. -/
def certV3 : VacantCubicCert where
  pos := ![.V3, .P1, .V1]
  neg := ![.P3, .V0, .P0]
  B3 := ![.P2, .P4, .P6]
  G5 := [0, 1110, 8275, 12936, 15550, 7275, 2761, 1257, 0, 1257]
  w1_5 := [0, 9330, 0, 8734, 0, 0, 15550, 0, 0, 0]
  piv10 := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  free6 := [11, 12, 13, 16, 17, 18]
  inv10_7 := [
    [2, 3, 4, 5, 0, 0, 2, 6, 6, 0], [0, 2, 0, 3, 0, 2, 2, 3, 2, 4],
    [0, 0, 6, 3, 0, 3, 2, 2, 3, 3], [0, 0, 4, 3, 4, 2, 2, 0, 3, 2],
    [0, 0, 3, 4, 3, 3, 0, 0, 1, 1], [0, 0, 2, 5, 2, 2, 0, 1, 3, 3],
    [0, 0, 6, 1, 6, 6, 0, 3, 3, 2], [0, 0, 4, 3, 4, 4, 0, 2, 2, 0],
    [0, 0, 2, 5, 0, 6, 2, 4, 5, 4], [0, 0, 3, 4, 3, 1, 0, 0, 5, 4]]
  C6_5 := [
    [0, 9427, 8102, 9079, 674, 4562, 6277, 239, 12855, 2503, 3698, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2637, 3941, 4303, 8368, 11037, 15707, 4614, 10790, 12969, 13033, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 11561, 4299, 13340, 12860, 3904, 9829, 9689, 13972, 8277, 2328, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1913, 8558, 4326, 11626, 2184, 2251, 11793, 15611, 6245, 9772, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 5832, 16140, 14167, 882, 12280, 7303, 7780, 14037, 16496, 13745, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 7628, 460, 13367, 7901, 14850, 15990, 10348, 15445, 16429, 6263, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]
  F5 := [8861, 3540, 3842, 13338, 4381, 1525, 0, 7142, 3731, 1]
  inv9_7 := [
    [4, 6, 2, 3, 5, 2, 0, 3, 3], [0, 1, 4, 5, 1, 4, 6, 3, 3], [1, 4, 6, 5, 0, 1, 2, 4, 3],
    [0, 4, 4, 5, 5, 4, 6, 4, 1], [2, 2, 0, 1, 1, 3, 0, 0, 0], [0, 5, 4, 5, 1, 1, 4, 3, 5],
    [0, 0, 0, 0, 0, 0, 0, 1, 0], [6, 6, 1, 3, 1, 1, 3, 3, 6], [6, 4, 5, 3, 2, 4, 4, 1, 5]]
  ms := ![248, 444, 424]

private theorem certV2_check : certV2.check = true := by decide +kernel
private theorem certV0_check : certV0.check = true := by decide +kernel
private theorem certV3_check : certV3.check = true := by decide +kernel

private lemma evalV_v3Int_mod5 (L : List ℤ) (Q : Disk11) :
    PadicInt.toZModPow 5 (Stage2.evalV 3 (v3Int L) (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2) =
      let x := (diskX5 Q).c0; let y := (diskY5 Q).c0; let z := (diskZ5 Q).c0
      (L.getD 0 0 : ZMod (7 ^ 5)) * x ^ 3 + (L.getD 1 0 : ZMod (7 ^ 5)) * x ^ 2 * y +
      (L.getD 2 0 : ZMod (7 ^ 5)) * x ^ 2 * z + (L.getD 3 0 : ZMod (7 ^ 5)) * x * y ^ 2 +
      (L.getD 4 0 : ZMod (7 ^ 5)) * x * y * z + (L.getD 5 0 : ZMod (7 ^ 5)) * x * z ^ 2 +
      (L.getD 6 0 : ZMod (7 ^ 5)) * y ^ 3 + (L.getD 7 0 : ZMod (7 ^ 5)) * y ^ 2 * z +
      (L.getD 8 0 : ZMod (7 ^ 5)) * y * z ^ 2 + (L.getD 9 0 : ZMod (7 ^ 5)) * z ^ 3 := by
  have hev0 : ∀ f : PowerSeries ℤ_[7],
      evalPS (7 * (0 : ℤ_[7])) (dvd_mul_right 7 0) f = PowerSeries.coeff 0 f := fun f => by
    change evalPSFun (7 * 0) f = _; rw [mul_zero, evalPSFun_zero_arg, PowerSeries.coeff_zero_eq_constantCoeff]
  have hx : PadicInt.toZModPow 5 (diskParam Q 0).1 = (diskX5 Q).c0 := by
    change PadicInt.toZModPow 5 (evalPS (7 * 0) _ (diskSpec Q).xPS) = _; rw [hev0]; exact congrArg ModSer5.c0 (toModSer5_coords Q).1
  have hy : PadicInt.toZModPow 5 (diskParam Q 0).2.1 = (diskY5 Q).c0 := by
    change PadicInt.toZModPow 5 (evalPS (7 * 0) _ (diskSpec Q).yPS) = _; rw [hev0]; exact congrArg ModSer5.c0 (toModSer5_coords Q).2.1
  have hz : PadicInt.toZModPow 5 (diskParam Q 0).2.2 = (diskZ5 Q).c0 := by
    change PadicInt.toZModPow 5 (evalPS (7 * 0) _ (diskSpec Q).zPS) = _; rw [hev0]; exact congrArg ModSer5.c0 (toModSer5_coords Q).2.2
  rw [evalV_v3Int]; simp only [map_add, map_mul, map_pow, map_intCast, hx, hy, hz]

private lemma evalV_v3Int_P6_of_532 (L : List ℤ)
    (h532 : (L.getD 0 0 : ℤ_[7]) * 5 ^ 3 + (L.getD 1 0 : ℤ_[7]) * 5 ^ 2 * 3 +
      (L.getD 2 0 : ℤ_[7]) * 5 ^ 2 * 2 + (L.getD 3 0 : ℤ_[7]) * 5 * 3 ^ 2 +
      (L.getD 4 0 : ℤ_[7]) * 5 * 3 * 2 + (L.getD 5 0 : ℤ_[7]) * 5 * 2 ^ 2 +
      (L.getD 6 0 : ℤ_[7]) * 3 ^ 3 + (L.getD 7 0 : ℤ_[7]) * 3 ^ 2 * 2 +
      (L.getD 8 0 : ℤ_[7]) * 3 * 2 ^ 2 + (L.getD 9 0 : ℤ_[7]) * 2 ^ 3 = 0) :
    Stage2.evalV 3 (v3Int L) (diskParam .P6 0).1 (diskParam .P6 0).2.1 (diskParam .P6 0).2.2 = 0 := by
  rcases diskParam_zero_coords .P6 with ⟨hx, hy, hz⟩
  rw [evalV_v3Int, hx, hy, hz]; simp only [diskSpec]
  have h5 : (5 : ℤ_[7]) * inv5Z7 = 1 := five_mul_inv5Z7
  have h5_ne : (5 : ℤ_[7]) ^ 3 ≠ 0 := by
    intro h0; have hq := congrArg (algebraMap ℤ_[7] ℚ_[7]) h0; norm_num at hq
  apply mul_left_cancel₀ h5_ne; rw [mul_zero]
  linear_combination h532 +
    (L.getD 1 0 * 5 ^ 2 * 3 + L.getD 2 0 * 5 ^ 2 * 2) * h5 +
    (L.getD 3 0 * 5 * 3 ^ 2 + L.getD 4 0 * 5 * 3 * 2 + L.getD 5 0 * 5 * 2 ^ 2) * (5 * inv5Z7 + 1) * h5 +
    (L.getD 6 0 * 3 ^ 3 + L.getD 7 0 * 3 ^ 2 * 2 + L.getD 8 0 * 3 * 2 ^ 2 + L.getD 9 0 * 2 ^ 3) *
      (25 * inv5Z7 ^ 2 + 5 * inv5Z7 + 1) * h5

/-- **Exact `V2` Cubic Relation**. -/
theorem vacant_V2_relation :
    ∃ (G F : Stage2.V 3 ℤ_[7])
      (hF_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F ≠ 0)
      (hG_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G ≠ 0)
      (m : Fin 3 → ℤ_[7]),
      (∀ i : Fin (Stage2.reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 G i) = (certV2.G5.getD i.1 0 : ZMod (7 ^ 5))) ∧
      (∀ i : Fin (Stage2.reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 F i) = (certV2.F5.getD i.1 0 : ZMod (7 ^ 5))) ∧
      (∀ r : Fin 3, PadicInt.toZModPow 4 (m r) = (certV2.ms r : ZMod (7 ^ 4))) ∧
      Stage2.divFuncRaw
        (Stage2.toFuncFieldUnit 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F) hF_ne /
         Stage2.toFuncFieldUnit 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G) hG_ne) =
        (∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (certV2.pos r) 0)) (1 : ℤ)) -
        (∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (certV2.neg r) 0)) (1 : ℤ)) +
        tinyDiv [(certV2.B3 0, m 0, 0), (certV2.B3 1, m 1, 0), (certV2.B3 2, m 2, 0)] := by
  let gA := v3Int [1, -2, -1, 1, 1, 0, 0, 0, 0, 0]
  let gB := v3Int [5, -7, -6, 2, 0, 1, 0, 5, 0, 0]
  let gC := v3Int [0, 1, -1, -1, 0, 1, 0, 0, 0, 0]
  let pV0 := diskParam .V0 0
  let G : Stage2.V 3 ℤ_[7] := Stage2.evalV 3 gB pV0.1 pV0.2.1 pV0.2.2 • gA - Stage2.evalV 3 gA pV0.1 pV0.2.1 pV0.2.2 • gB
  let w1 : Stage2.V 3 ℤ_[7] := Stage2.evalV 3 gC pV0.1 pV0.2.1 pV0.2.2 • gA - Stage2.evalV 3 gA pV0.1 pV0.2.1 pV0.2.2 • gC
  have hg_van : ∀ (Q : Disk11), Q ∈ ([Disk11.P1, .P3, .P4, .P2, .P6] : List Disk11) →
      Stage2.evalV 3 gA (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0 ∧
      Stage2.evalV 3 gB (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0 ∧
      Stage2.evalV 3 gC (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0 := by
    intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl
    · rcases diskParam_zero_coords .P1 with ⟨hx, hy, hz⟩; refine ⟨?_, ?_, ?_⟩ <;> (rw [evalV_v3Int, hx, hy, hz]; simp only [diskSpec, List.getD_cons_zero, List.getD_cons_succ]; norm_num)
    · rcases diskParam_zero_coords .P3 with ⟨hx, hy, hz⟩; refine ⟨?_, ?_, ?_⟩ <;> (rw [evalV_v3Int, hx, hy, hz]; simp only [diskSpec, List.getD_cons_zero, List.getD_cons_succ]; norm_num)
    · rcases diskParam_zero_coords .P4 with ⟨hx, hy, hz⟩; refine ⟨?_, ?_, ?_⟩ <;> (rw [evalV_v3Int, hx, hy, hz]; simp only [diskSpec, List.getD_cons_zero, List.getD_cons_succ]; norm_num)
    · rcases diskParam_zero_coords .P2 with ⟨hx, hy, hz⟩; refine ⟨?_, ?_, ?_⟩ <;> (rw [evalV_v3Int, hx, hy, hz]; simp only [diskSpec, List.getD_cons_zero, List.getD_cons_succ]; norm_num)
    · refine ⟨evalV_v3Int_P6_of_532 _ (by norm_num), evalV_v3Int_P6_of_532 _ (by norm_num), evalV_v3Int_P6_of_532 _ (by norm_num)⟩
  have hG5 : ∀ i : Fin (Stage2.reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 G i) = (certV2.G5.getD i.1 0 : ZMod (7 ^ 5)) := by
    intro i; simp only [G, finOfVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
      pV0, gA, gB, evalV_v3Int_mod5]
    simp only [v3Int, vecOfFin, Equiv.apply_symm_apply, map_intCast]
    have h10 : (Stage2.reducedMonList 3).length = 10 := by decide
    have hi : i.1 < 10 := h10 ▸ i.2
    interval_cases h : i.1 <;> decide +kernel
  have hw1_5 : ∀ i : Fin (Stage2.reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 w1 i) = (certV2.w1_5.getD i.1 0 : ZMod (7 ^ 5)) := by
    intro i; simp only [w1, finOfVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
      pV0, gA, gC, evalV_v3Int_mod5]
    simp only [v3Int, vecOfFin, Equiv.apply_symm_apply, map_intCast]
    have h10 : (Stage2.reducedMonList 3).length = 10 := by decide
    have hi : i.1 < 10 := h10 ▸ i.2
    interval_cases h : i.1 <;> decide +kernel
  obtain ⟨F, hF_ne, hG_ne, m, hF5, hm4, hdiv⟩ :=
    vacant_cubic_relation certV2 certV2_check (by decide) G w1 hG5 hw1_5
      (fun r => by fin_cases r <;> exact evalV_det2_of_zero _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1)
      (fun r => by fin_cases r
                   · exact evalV_det2_of_zero _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1
                   · exact evalV_det2_of_zero _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1
                   · exact evalV_det2_zero gA gB .V0)
      (fun r => by fin_cases r <;> exact evalV_det2_of_zero _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.2)
      (fun r => by fin_cases r
                   · exact evalV_det2_of_zero _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.2
                   · exact evalV_det2_of_zero _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.2
                   · exact evalV_det2_zero gA gC .V0)
      (fun r => by fin_cases r <;> decide +kernel)
      (fun r => by fin_cases r <;> exact ⟨by decide +kernel, by decide +kernel⟩)
      (fun r => by fin_cases r <;> decide +kernel)
  exact ⟨G, F, hF_ne, hG_ne, m, hG5, hF5, hm4, hdiv⟩

/-- **Exact `V0` Cubic Relation**. -/
theorem vacant_V0_relation :
    ∃ (G F : Stage2.V 3 ℤ_[7])
      (hF_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F ≠ 0)
      (hG_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G ≠ 0)
      (m : Fin 3 → ℤ_[7]),
      (∀ i : Fin (Stage2.reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 G i) = (certV0.G5.getD i.1 0 : ZMod (7 ^ 5))) ∧
      (∀ i : Fin (Stage2.reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 F i) = (certV0.F5.getD i.1 0 : ZMod (7 ^ 5))) ∧
      (∀ r : Fin 3, PadicInt.toZModPow 4 (m r) = (certV0.ms r : ZMod (7 ^ 4))) ∧
      Stage2.divFuncRaw
        (Stage2.toFuncFieldUnit 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F) hF_ne /
         Stage2.toFuncFieldUnit 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G) hG_ne) =
        (∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (certV0.pos r) 0)) (1 : ℤ)) -
        (∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (certV0.neg r) 0)) (1 : ℤ)) +
        tinyDiv [(certV0.B3 0, m 0, 0), (certV0.B3 1, m 1, 0), (certV0.B3 2, m 2, 0)] := by
  let gA := v3Int [1, 0, -16, 15, 0, 0, 0, 0, 0, 0]
  let gB := v3Int [2, 0, -7, 0, 0, 5, 0, 0, 0, 0]
  let gC := v3Int [-29, -5, 104, 0, 5, 0, 0, -75, 0, 0]
  let gD := v3Int [3, -5, -3, 0, 5, 0, 0, 0, 0, 0]
  let pV2 := diskParam .V2 0; let pV3 := diskParam .V3 0
  let a1 := Stage2.evalV 3 gA pV2.1 pV2.2.1 pV2.2.2; let b1 := Stage2.evalV 3 gB pV2.1 pV2.2.1 pV2.2.2
  let c1 := Stage2.evalV 3 gC pV2.1 pV2.2.1 pV2.2.2; let d1 := Stage2.evalV 3 gD pV2.1 pV2.2.1 pV2.2.2
  let a2 := Stage2.evalV 3 gA pV3.1 pV3.2.1 pV3.2.2; let b2 := Stage2.evalV 3 gB pV3.1 pV3.2.1 pV3.2.2
  let c2 := Stage2.evalV 3 gC pV3.1 pV3.2.1 pV3.2.2; let d2 := Stage2.evalV 3 gD pV3.1 pV3.2.1 pV3.2.2
  let G : Stage2.V 3 ℤ_[7] := (b1 * c2 - c1 * b2) • gA + (c1 * a2 - a1 * c2) • gB + (a1 * b2 - b1 * a2) • gC
  let w1 : Stage2.V 3 ℤ_[7] := (b1 * d2 - d1 * b2) • gA + (d1 * a2 - a1 * d2) • gB + (a1 * b2 - b1 * a2) • gD
  have hg_van : ∀ (Q : Disk11), Q ∈ ([Disk11.P4, .P6, .P1, .P5] : List Disk11) →
      Stage2.evalV 3 gA (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0 ∧
      Stage2.evalV 3 gB (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0 ∧
      Stage2.evalV 3 gC (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0 ∧
      Stage2.evalV 3 gD (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0 := by
    intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · rcases diskParam_zero_coords .P4 with ⟨hx, hy, hz⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [evalV_v3Int, hx, hy, hz]; simp only [diskSpec, List.getD_cons_zero, List.getD_cons_succ]; norm_num)
    · refine ⟨evalV_v3Int_P6_of_532 _ (by norm_num), evalV_v3Int_P6_of_532 _ (by norm_num),
              evalV_v3Int_P6_of_532 _ (by norm_num), evalV_v3Int_P6_of_532 _ (by norm_num)⟩
    · rcases diskParam_zero_coords .P1 with ⟨hx, hy, hz⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [evalV_v3Int, hx, hy, hz]; simp only [diskSpec, List.getD_cons_zero, List.getD_cons_succ]; norm_num)
    · rcases diskParam_zero_coords .P5 with ⟨hx, hy, hz⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [evalV_v3Int, hx, hy, hz]; simp only [diskSpec, List.getD_cons_zero, List.getD_cons_succ]; norm_num)
  have hG5 : ∀ i : Fin (Stage2.reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 G i) = (certV0.G5.getD i.1 0 : ZMod (7 ^ 5)) := by
    intro i; simp only [G, a1, b1, c1, a2, b2, c2, finOfVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_sub, map_mul, pV2, pV3, gA, gB, gC, evalV_v3Int_mod5]
    simp only [v3Int, vecOfFin, Equiv.apply_symm_apply, map_intCast]
    have h10 : (Stage2.reducedMonList 3).length = 10 := by decide
    have hi : i.1 < 10 := h10 ▸ i.2
    interval_cases h : i.1 <;> decide +kernel
  have hw1_5 : ∀ i : Fin (Stage2.reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 w1 i) = (certV0.w1_5.getD i.1 0 : ZMod (7 ^ 5)) := by
    intro i; simp only [w1, a1, b1, d1, a2, b2, d2, finOfVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_sub, map_mul, pV2, pV3, gA, gB, gD, evalV_v3Int_mod5]
    simp only [v3Int, vecOfFin, Equiv.apply_symm_apply, map_intCast]
    have h10 : (Stage2.reducedMonList 3).length = 10 := by decide
    have hi : i.1 < 10 := h10 ▸ i.2
    interval_cases h : i.1 <;> decide +kernel
  obtain ⟨F, hF_ne, hG_ne, m, hF5, hm4, hdiv⟩ :=
    vacant_cubic_relation certV0 certV0_check (by decide) G w1 hG5 hw1_5
      (fun r => by fin_cases r
                   · exact evalV_det3_of_zero _ _ _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1 (hg_van _ (by decide)).2.2.1
                   · exact evalV_det3_of_zero _ _ _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1 (hg_van _ (by decide)).2.2.1
                   · exact evalV_det3_zero_1 gA gB gC .V2 .V3)
      (fun r => by fin_cases r
                   · exact evalV_det3_of_zero _ _ _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1 (hg_van _ (by decide)).2.2.1
                   · exact evalV_det3_of_zero _ _ _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1 (hg_van _ (by decide)).2.2.1
                   · exact evalV_det3_zero_2 gA gB gC .V2 .V3)
      (fun r => by fin_cases r
                   · exact evalV_det3_of_zero _ _ _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1 (hg_van _ (by decide)).2.2.2
                   · exact evalV_det3_of_zero _ _ _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1 (hg_van _ (by decide)).2.2.2
                   · exact evalV_det3_zero_1 gA gB gD .V2 .V3)
      (fun r => by fin_cases r
                   · exact evalV_det3_of_zero _ _ _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1 (hg_van _ (by decide)).2.2.2
                   · exact evalV_det3_of_zero _ _ _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1 (hg_van _ (by decide)).2.2.2
                   · exact evalV_det3_zero_2 gA gB gD .V2 .V3)
      (fun r => by fin_cases r <;> decide +kernel)
      (fun r => by fin_cases r <;> exact ⟨by decide +kernel, by decide +kernel⟩)
      (fun r => by fin_cases r <;> decide +kernel)
  exact ⟨G, F, hF_ne, hG_ne, m, hG5, hF5, hm4, hdiv⟩

/-- **Exact `V3` Cubic Relation**. -/
theorem vacant_V3_relation :
    ∃ (G F : Stage2.V 3 ℤ_[7])
      (hF_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F ≠ 0)
      (hG_ne : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G ≠ 0)
      (m : Fin 3 → ℤ_[7]),
      (∀ i : Fin (Stage2.reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 G i) = (certV3.G5.getD i.1 0 : ZMod (7 ^ 5))) ∧
      (∀ i : Fin (Stage2.reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 F i) = (certV3.F5.getD i.1 0 : ZMod (7 ^ 5))) ∧
      (∀ r : Fin 3, PadicInt.toZModPow 4 (m r) = (certV3.ms r : ZMod (7 ^ 4))) ∧
      Stage2.divFuncRaw
        (Stage2.toFuncFieldUnit 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F) hF_ne /
         Stage2.toFuncFieldUnit 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G) hG_ne) =
        (∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (certV3.pos r) 0)) (1 : ℤ)) -
        (∑ r : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (certV3.neg r) 0)) (1 : ℤ)) +
        tinyDiv [(certV3.B3 0, m 0, 0), (certV3.B3 1, m 1, 0), (certV3.B3 2, m 2, 0)] := by
  let gA := v3Int [0, 4, -1, -9, 0, 1, 5, 0, 0, 0]
  let gB := v3Int [0, 9, -5, -9, -5, 0, 0, 5, 0, 5]
  let gC := v3Int [0, 1, -1, -1, 0, 1, 0, 0, 0, 0]
  let pV0 := diskParam .V0 0
  let G : Stage2.V 3 ℤ_[7] := Stage2.evalV 3 gB pV0.1 pV0.2.1 pV0.2.2 • gA - Stage2.evalV 3 gA pV0.1 pV0.2.1 pV0.2.2 • gB
  let w1 : Stage2.V 3 ℤ_[7] := Stage2.evalV 3 gC pV0.1 pV0.2.1 pV0.2.2 • gA - Stage2.evalV 3 gA pV0.1 pV0.2.1 pV0.2.2 • gC
  have hg_van : ∀ (Q : Disk11), Q ∈ ([Disk11.P3, .P0, .P2, .P4, .P6] : List Disk11) →
      Stage2.evalV 3 gA (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0 ∧
      Stage2.evalV 3 gB (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0 ∧
      Stage2.evalV 3 gC (diskParam Q 0).1 (diskParam Q 0).2.1 (diskParam Q 0).2.2 = 0 := by
    intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl | rfl
    · rcases diskParam_zero_coords .P3 with ⟨hx, hy, hz⟩; refine ⟨?_, ?_, ?_⟩ <;> (rw [evalV_v3Int, hx, hy, hz]; simp only [diskSpec, List.getD_cons_zero, List.getD_cons_succ]; norm_num)
    · rcases diskParam_zero_coords .P0 with ⟨hx, hy, hz⟩; refine ⟨?_, ?_, ?_⟩ <;> (rw [evalV_v3Int, hx, hy, hz]; simp only [diskSpec, List.getD_cons_zero, List.getD_cons_succ]; norm_num)
    · rcases diskParam_zero_coords .P2 with ⟨hx, hy, hz⟩; refine ⟨?_, ?_, ?_⟩ <;> (rw [evalV_v3Int, hx, hy, hz]; simp only [diskSpec, List.getD_cons_zero, List.getD_cons_succ]; norm_num)
    · rcases diskParam_zero_coords .P4 with ⟨hx, hy, hz⟩; refine ⟨?_, ?_, ?_⟩ <;> (rw [evalV_v3Int, hx, hy, hz]; simp only [diskSpec, List.getD_cons_zero, List.getD_cons_succ]; norm_num)
    · refine ⟨evalV_v3Int_P6_of_532 _ (by norm_num), evalV_v3Int_P6_of_532 _ (by norm_num), evalV_v3Int_P6_of_532 _ (by norm_num)⟩
  have hG5 : ∀ i : Fin (Stage2.reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 G i) = (certV3.G5.getD i.1 0 : ZMod (7 ^ 5)) := by
    intro i; simp only [G, finOfVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
      pV0, gA, gB, evalV_v3Int_mod5]
    simp only [v3Int, vecOfFin, Equiv.apply_symm_apply, map_intCast]
    have h10 : (Stage2.reducedMonList 3).length = 10 := by decide
    have hi : i.1 < 10 := h10 ▸ i.2
    interval_cases h : i.1 <;> decide +kernel
  have hw1_5 : ∀ i : Fin (Stage2.reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 w1 i) = (certV3.w1_5.getD i.1 0 : ZMod (7 ^ 5)) := by
    intro i; simp only [w1, finOfVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
      pV0, gA, gC, evalV_v3Int_mod5]
    simp only [v3Int, vecOfFin, Equiv.apply_symm_apply, map_intCast]
    have h10 : (Stage2.reducedMonList 3).length = 10 := by decide
    have hi : i.1 < 10 := h10 ▸ i.2
    interval_cases h : i.1 <;> decide +kernel
  obtain ⟨F, hF_ne, hG_ne, m, hF5, hm4, hdiv⟩ :=
    vacant_cubic_relation certV3 certV3_check (by decide) G w1 hG5 hw1_5
      (fun r => by fin_cases r
                   · exact evalV_det2_of_zero _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1
                   · exact evalV_det2_zero gA gB .V0
                   · exact evalV_det2_of_zero _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1)
      (fun r => by fin_cases r <;> exact evalV_det2_of_zero _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.1)
      (fun r => by fin_cases r
                   · exact evalV_det2_of_zero _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.2
                   · exact evalV_det2_zero gA gC .V0
                   · exact evalV_det2_of_zero _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.2)
      (fun r => by fin_cases r <;> exact evalV_det2_of_zero _ _ _ _ _ _ _ (hg_van _ (by decide)).1 (hg_van _ (by decide)).2.2)
      (fun r => by fin_cases r <;> decide +kernel)
      (fun r => by fin_cases r <;> exact ⟨by decide +kernel, by decide +kernel⟩)
      (fun r => by fin_cases r <;> decide +kernel)
  exact ⟨G, F, hF_ne, hG_ne, m, hG5, hF5, hm4, hdiv⟩

/-- Exact mod-`7^4` coordinates of `V2`: `![1707, 747, 1729]`. -/
theorem toZModPow4_aCoordsQ7_V2 (j : Fin 3) :
    PadicInt.toZModPow 4 (aCoordsQ7 (Stage2.jEmb (diskParamPt .V2 0)) j) =
      (![1707, 747, 1729] : Fin 3 → ZMod (7 ^ 4)) j := by
  obtain ⟨_, _, _, _, m, _, _, hm4, hdiv⟩ := vacant_V2_relation
  have hrel := congrArg (fun v : Fin 3 → ℤ_[7] => PadicInt.toZModPow 4 (v j))
    (aCoordsQ7_of_vacant_cubic certV2.pos certV2.neg certV2.B3 m _ hdiv)
  simp only [certV2, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    aCoordsQ7_P0, aCoordsQ7_P1, aCoordsQ7_P3, aCoordsQ7_P4, aCoordsQ7_P5,
    map_sub (PadicInt.toZModPow 4), map_add (PadicInt.toZModPow 4), map_neg (PadicInt.toZModPow 4),
    toZModPow4_aCoordsQ7_tiny, hm4] at hrel
  have hval : PadicInt.toZModPow 4 (aCoordsQ7 (Stage2.jEmb (diskParamPt .V2 0)) j) =
      -(aCoordsTiny4 .P2 1691 j + aCoordsTiny4 .P6 1292 j + aCoordsTiny4 .V0 1370 j) +
      ((![1, 0, 0] : Fin 3 → ZMod (7 ^ 4)) j + (![-2, -1, 3] : Fin 3 → ZMod (7 ^ 4)) j +
        (![0, 0, 1] : Fin 3 → ZMod (7 ^ 4)) j) -
      ((![2, 2, -4] : Fin 3 → ZMod (7 ^ 4)) j + (![0, 0, 0] : Fin 3 → ZMod (7 ^ 4)) j) := by
    fin_cases j <;> (dsimp at hrel ⊢; simp only [map_zero, map_one, map_neg, map_ofNat] at hrel; linear_combination hrel)
  rw [hval]; fin_cases j <;> decide +kernel

/-- Exact mod-`7^4` coordinates of `V0`: `![2369, 648, 2013]`. -/
theorem toZModPow4_aCoordsQ7_V0 (j : Fin 3) :
    PadicInt.toZModPow 4 (aCoordsQ7 (Stage2.jEmb (diskParamPt .V0 0)) j) =
      (![2369, 648, 2013] : Fin 3 → ZMod (7 ^ 4)) j := by
  obtain ⟨_, _, _, _, m, _, _, hm4, hdiv⟩ := vacant_V0_relation
  have hrel := congrArg (fun v : Fin 3 → ℤ_[7] => PadicInt.toZModPow 4 (v j))
    (aCoordsQ7_of_vacant_cubic certV0.pos certV0.neg certV0.B3 m _ hdiv)
  simp only [certV0, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    aCoordsQ7_P0, aCoordsQ7_P3, aCoordsQ7_P4, aCoordsQ7_P6,
    map_sub (PadicInt.toZModPow 4), map_add (PadicInt.toZModPow 4), map_neg (PadicInt.toZModPow 4),
    toZModPow4_aCoordsQ7_tiny, hm4, toZModPow4_aCoordsQ7_V2] at hrel
  have hval : PadicInt.toZModPow 4 (aCoordsQ7 (Stage2.jEmb (diskParamPt .V0 0)) j) =
      -(aCoordsTiny4 .P1 541 j + aCoordsTiny4 .P5 1968 j + aCoordsTiny4 .V3 2391 j) +
      ((![0, 0, 1] : Fin 3 → ZMod (7 ^ 4)) j + (![3, 0, -3] : Fin 3 → ZMod (7 ^ 4)) j +
        (![1707, 747, 1729] : Fin 3 → ZMod (7 ^ 4)) j) -
      ((![-2, -1, 3] : Fin 3 → ZMod (7 ^ 4)) j + (![0, 0, 0] : Fin 3 → ZMod (7 ^ 4)) j) := by
    fin_cases j <;> (dsimp at hrel ⊢; simp only [map_zero, map_one, map_neg, map_ofNat] at hrel; linear_combination hrel)
  rw [hval]; fin_cases j <;> decide +kernel

/-- Exact mod-`7^4` coordinates of `V1`: `![35, 1755, 385]`. -/
theorem toZModPow4_aCoordsQ7_V1 (j : Fin 3) :
    PadicInt.toZModPow 4 (aCoordsQ7 (Stage2.jEmb (diskParamPt .V1 0)) j) =
      (![35, 1755, 385] : Fin 3 → ZMod (7 ^ 4)) j := by
  have h := congrArg (fun v : Fin 3 → ℤ_[7] => PadicInt.toZModPow 4 (v j)) aCoordsQ7_V1_eq
  simp only [Pi.sub_apply, map_sub, toZModPow4_aCoordsQ7_V0] at h
  rw [h]; fin_cases j <;> (dsimp; simp only [map_neg, map_ofNat]; decide)

/-- Exact mod-`7^4` coordinates of `V3`: `![240, 6, 289]`. -/
theorem toZModPow4_aCoordsQ7_V3 (j : Fin 3) :
    PadicInt.toZModPow 4 (aCoordsQ7 (Stage2.jEmb (diskParamPt .V3 0)) j) =
      (![240, 6, 289] : Fin 3 → ZMod (7 ^ 4)) j := by
  obtain ⟨_, _, _, _, m, _, _, hm4, hdiv⟩ := vacant_V3_relation
  have hrel := congrArg (fun v : Fin 3 → ℤ_[7] => PadicInt.toZModPow 4 (v j))
    (aCoordsQ7_of_vacant_cubic certV3.pos certV3.neg certV3.B3 m _ hdiv)
  simp only [certV3, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    aCoordsQ7_P0, aCoordsQ7_P1, aCoordsQ7_P3,
    map_sub (PadicInt.toZModPow 4), map_add (PadicInt.toZModPow 4), map_neg (PadicInt.toZModPow 4),
    toZModPow4_aCoordsQ7_tiny, hm4,
    toZModPow4_aCoordsQ7_V0, toZModPow4_aCoordsQ7_V1] at hrel
  have hval : PadicInt.toZModPow 4 (aCoordsQ7 (Stage2.jEmb (diskParamPt .V3 0)) j) =
      -(aCoordsTiny4 .P2 248 j + aCoordsTiny4 .P4 444 j + aCoordsTiny4 .P6 424 j) +
      ((![-2, -1, 3] : Fin 3 → ZMod (7 ^ 4)) j + (![2369, 648, 2013] : Fin 3 → ZMod (7 ^ 4)) j +
        (![0, 0, 0] : Fin 3 → ZMod (7 ^ 4)) j) -
      ((![1, 0, 0] : Fin 3 → ZMod (7 ^ 4)) j + (![35, 1755, 385] : Fin 3 → ZMod (7 ^ 4)) j) := by
    fin_cases j <;> (dsimp at hrel ⊢; simp only [map_zero, map_one, map_neg, map_ofNat] at hrel; linear_combination hrel)
  rw [hval]; fin_cases j <;> decide +kernel

end BdmtvSplitCartan13.Stage4

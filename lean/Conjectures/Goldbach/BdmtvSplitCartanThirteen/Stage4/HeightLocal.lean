import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalBridge
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalCertsD2
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalCertsD4
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height Pairing & 7-Adic Jacobian Logarithm over `ℚ`

Unified top-level module for the 7-adic Coleman-Gross local height pairing `h7Loc` and the
7-adic Jacobian logarithm `log7Pic0` / `aCoords` on `Q_f / ℚ`:

1. **7-Adic Jacobian Logarithm on the Mordell-Weil Basis (`D₁, D₂, D₄`)**:
   - Proves `toZModPow5_log7Pic0_D1`, `toZModPow5_log7Pic0_D2`, `toZModPow5_log7Pic0_D4`,
     matching `PadicIntegrals.toZModPow5_log7BasisMat` exactly modulo `7^5`.
   - Constructs `trueLog7BasisMat`, `trueLog7BasisMatDiv7`, `trueLog7BasisMatDiv7Inv`, and the
     exact coordinate homomorphism `aCoords : Stage2.Pic0 ℚ →+ (Fin 3 → ℤ_[7])` satisfying
     `aCoords (Stage2.D1_pic0 ℚ) = ![1, 0, 0]`, `aCoords (Stage2.D2_pic0 ℚ) = ![0, 1, 0]`,
     `aCoords (Stage2.D4_pic0 ℚ) = ![0, 0, 1]`, and mod-`7^4` agreement with
     `PadicIntegrals.log7BasisMatDiv7Inv`.
2. **Exact Global Height Matrix Verification mod `7^5`**:
   - Proves `h7Loc_all8_match_Gmat_mod5`, verifying that `PadicInt.toZModPow 5 (-h7Loc (P_a - P_b) (P_c - P_d))`
     agrees with `LocalPsiPoly.Gmat` modulo `7^5` on all 8 disjoint rational point pairs.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical Matrix
/-! ## Section 1: 7-Adic Jacobian Logarithm on `(D₁, D₂, D₄)` and Exact `aCoords` -/

private theorem pt_P1_Q7_eq :
    Stage2.P1_pt ℚ_[7] = Stage2.mkPt ((0 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) ptD1_ne ptD1_qfPoly := by
  rw [Stage2.P1_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩

private theorem pt_P2_Q7_eq :
    Stage2.P2_pt ℚ_[7] = Stage2.mkPt ((1 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) ptD2_ne ptD2_qfPoly := by
  rw [Stage2.P2_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩

private theorem pt_P4_Q7_eq :
    Stage2.P4_pt ℚ_[7] = Stage2.mkPt ((1 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ptD4_ne ptD4_qfPoly := by
  rw [Stage2.P4_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩

/-- Exact mod-`7^5` evaluation of `log7Pic0 (D₁)` matching row `0` of `log7BasisMat`. -/
theorem toZModPow5_log7Pic0_D1 (i : Fin 3) :
    PadicInt.toZModPow 5 (log7Pic0 (Stage2.D1_pic0 ℚ) i) =
      ((PadicInt.toZModPow 5).mapMatrix log7BasisMat) 0 i := by
  rw [toZModPow5_log7BasisMat]
  change PadicInt.toZModPow 5 (log7Pic0Q7 (Stage2.mapPic0 (algebraMap ℚ ℚ_[7]) (Stage2.jEmb (Stage2.P1_pt ℚ))) i) = _
  rw [Stage2.mapPic0_jEmb, Stage2.mapPt_P1, pt_P1_Q7_eq, toZModPow5_log7Pic0_of_chain chainResultD1 i]
  fin_cases i <;> decide +kernel

/-- Exact mod-`7^5` evaluation of `log7Pic0 (D₂)` matching row `1` of `log7BasisMat`. -/
theorem toZModPow5_log7Pic0_D2 (i : Fin 3) :
    PadicInt.toZModPow 5 (log7Pic0 (Stage2.D2_pic0 ℚ) i) =
      ((PadicInt.toZModPow 5).mapMatrix log7BasisMat) 1 i := by
  rw [toZModPow5_log7BasisMat]
  change PadicInt.toZModPow 5 (log7Pic0Q7 (Stage2.mapPic0 (algebraMap ℚ ℚ_[7]) (Stage2.jEmb (Stage2.P2_pt ℚ))) i) = _
  rw [Stage2.mapPic0_jEmb, Stage2.mapPt_P2, pt_P2_Q7_eq, toZModPow5_log7Pic0_of_chain chainResultD2 i]
  fin_cases i <;> decide +kernel

/-- Exact mod-`7^5` evaluation of `log7Pic0 (D₄)` matching row `2` of `log7BasisMat`. -/
theorem toZModPow5_log7Pic0_D4 (i : Fin 3) :
    PadicInt.toZModPow 5 (log7Pic0 (Stage2.D4_pic0 ℚ) i) =
      ((PadicInt.toZModPow 5).mapMatrix log7BasisMat) 2 i := by
  rw [toZModPow5_log7BasisMat]
  change PadicInt.toZModPow 5 (log7Pic0Q7 (Stage2.mapPic0 (algebraMap ℚ ℚ_[7]) (Stage2.jEmb (Stage2.P4_pt ℚ))) i) = _
  rw [Stage2.mapPic0_jEmb, Stage2.mapPt_P4, pt_P4_Q7_eq, toZModPow5_log7Pic0_of_chain chainResultD4 i]
  fin_cases i <;> decide +kernel

/-- True `3 × 3` Jacobian 7-adic logarithm matrix with rows `log7Pic0 (D₁), log7Pic0 (D₂), log7Pic0 (D₄)`. -/
noncomputable def trueLog7BasisMat : Matrix (Fin 3) (Fin 3) ℤ_[7] :=
  Matrix.of fun k i =>
    match k with
    | 0 => log7Pic0 (Stage2.D1_pic0 ℚ) i
    | 1 => log7Pic0 (Stage2.D2_pic0 ℚ) i
    | 2 => log7Pic0 (Stage2.D4_pic0 ℚ) i

theorem seven_dvd_trueLog7BasisMat (k i : Fin 3) :
    (7 : ℤ_[7]) ∣ trueLog7BasisMat k i := by
  fin_cases k
  · exact seven_dvd_log7Pic0 (Stage2.D1_pic0 ℚ) i
  · exact seven_dvd_log7Pic0 (Stage2.D2_pic0 ℚ) i
  · exact seven_dvd_log7Pic0 (Stage2.D4_pic0 ℚ) i

/-- Scaled matrix `trueLog7BasisMat / 7` over `ℤ_[7]`. -/
noncomputable def trueLog7BasisMatDiv7 : Matrix (Fin 3) (Fin 3) ℤ_[7] :=
  Matrix.of fun k i => divSeven (seven_dvd_trueLog7BasisMat k i)

theorem trueLog7BasisMat_eq_seven_smul_div7 :
    trueLog7BasisMat = (7 : ℤ_[7]) • trueLog7BasisMatDiv7 := by
  apply Matrix.ext; intro k i
  exact (seven_mul_divSeven (seven_dvd_trueLog7BasisMat k i)).symm

/-- Exact agreement `trueLog7BasisMat ≡ log7BasisMat (mod 7^5)`. -/
theorem toZModPow5_trueLog7BasisMat :
    (PadicInt.toZModPow 5).mapMatrix trueLog7BasisMat =
      (PadicInt.toZModPow 5).mapMatrix log7BasisMat := by
  ext k i
  fin_cases k
  · exact toZModPow5_log7Pic0_D1 i
  · exact toZModPow5_log7Pic0_D2 i
  · exact toZModPow5_log7Pic0_D4 i

private theorem seven_ne_zero_padicInt : (7 : ℤ_[7]) ≠ 0 := by
  intro h; have hq := congrArg (algebraMap ℤ_[7] ℚ_[7]) h; norm_num at hq

private theorem toZModPow4_divSeven_eq {x y : ℤ_[7]} (hx : (7 : ℤ_[7]) ∣ x) (hy : (7 : ℤ_[7]) ∣ y)
    (h5 : PadicInt.toZModPow 5 x = PadicInt.toZModPow 5 y) :
    PadicInt.toZModPow 4 (divSeven hx) = PadicInt.toZModPow 4 (divSeven hy) := by
  have hsub : (7 : ℤ_[7]) * (divSeven hx - divSeven hy) = x - y := by
    rw [mul_sub, seven_mul_divSeven, seven_mul_divSeven]
  have hd5 : (7 : ℤ_[7]) ^ 5 ∣ (7 : ℤ_[7]) * (divSeven hx - divSeven hy) := by
    rw [hsub, ← toZModPow_eq_zero_iff_dvd_seven_pow, map_sub, h5, sub_self]
  have hd4 : (7 : ℤ_[7]) ^ 4 ∣ (divSeven hx - divSeven hy) := by
    have hpow : (7 : ℤ_[7]) ^ 5 = 7 * (7 : ℤ_[7]) ^ 4 := by ring
    rw [hpow] at hd5
    exact (mul_dvd_mul_iff_left seven_ne_zero_padicInt).mp hd5
  have hz := (toZModPow_eq_zero_iff_dvd_seven_pow 4 _).mpr hd4
  rw [map_sub, sub_eq_zero] at hz
  exact hz

/-- Exact agreement `trueLog7BasisMat / 7 ≡ log7BasisMat / 7 (mod 7^4)`. -/
theorem toZModPow4_trueLog7BasisMatDiv7 :
    (PadicInt.toZModPow 4).mapMatrix trueLog7BasisMatDiv7 =
      (PadicInt.toZModPow 4).mapMatrix log7BasisMatDiv7 := by
  ext k i
  have h5 := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 5)) => M k i) toZModPow5_trueLog7BasisMat
  exact toZModPow4_divSeven_eq (seven_dvd_trueLog7BasisMat k i) (seven_dvd_log7BasisMat k i) h5

theorem det_trueLog7BasisMatDiv7_mod7 :
    PadicInt.toZMod trueLog7BasisMatDiv7.det = 1 := by
  have h4 : PadicInt.toZModPow 4 trueLog7BasisMatDiv7.det = PadicInt.toZModPow 4 log7BasisMatDiv7.det := by
    rw [RingHom.map_det, RingHom.map_det, toZModPow4_trueLog7BasisMatDiv7]
  rw [← toZMod_comp_toZModPow 4 (by omega) trueLog7BasisMatDiv7.det, h4,
    toZMod_comp_toZModPow 4 (by omega) log7BasisMatDiv7.det, det_log7BasisMatDiv7_mod7]

theorem isUnit_det_trueLog7BasisMatDiv7 : IsUnit trueLog7BasisMatDiv7.det :=
  (isUnit_iff_toZMod_ne_zero _).mpr (by rw [det_trueLog7BasisMatDiv7_mod7]; decide)

/-- Exact inverse `(trueLog7BasisMat / 7)⁻¹` in `Matrix (Fin 3) (Fin 3) ℤ_[7]`. -/
noncomputable def trueLog7BasisMatDiv7Inv : Matrix (Fin 3) (Fin 3) ℤ_[7] :=
  invOfToZModNeZero trueLog7BasisMatDiv7.det (by rw [det_trueLog7BasisMatDiv7_mod7]; decide) •
    trueLog7BasisMatDiv7.adjugate

theorem trueLog7BasisMatDiv7_mul_inv :
    trueLog7BasisMatDiv7 * trueLog7BasisMatDiv7Inv = 1 := by
  unfold trueLog7BasisMatDiv7Inv
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, invOfToZModNeZero_mul, one_smul]

theorem trueLog7BasisMatDiv7_inv_mul :
    trueLog7BasisMatDiv7Inv * trueLog7BasisMatDiv7 = 1 := by
  unfold trueLog7BasisMatDiv7Inv
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, invOfToZModNeZero_mul, one_smul]

/-- Exact mod-`7^4` agreement `(trueLog7BasisMat / 7)⁻¹ ≡ (log7BasisMat / 7)⁻¹ (mod 7^4)`. -/
theorem toZModPow4_trueLog7BasisMatDiv7Inv :
    (PadicInt.toZModPow 4).mapMatrix trueLog7BasisMatDiv7Inv =
      (PadicInt.toZModPow 4).mapMatrix log7BasisMatDiv7Inv := by
  set A := (PadicInt.toZModPow 4).mapMatrix trueLog7BasisMatDiv7
  set B := (PadicInt.toZModPow 4).mapMatrix trueLog7BasisMatDiv7Inv
  set C := (PadicInt.toZModPow 4).mapMatrix log7BasisMatDiv7Inv
  have hAB : A * B = 1 := by
    have h := congrArg ((PadicInt.toZModPow 4).mapMatrix) trueLog7BasisMatDiv7_mul_inv
    simpa only [map_mul, map_one] using h
  have hCA : C * A = 1 := by
    have h := congrArg ((PadicInt.toZModPow 4).mapMatrix) log7BasisMatDiv7_inv_mul
    rw [map_mul, map_one, ← toZModPow4_trueLog7BasisMatDiv7] at h
    exact h
  calc B = 1 * B := (Matrix.one_mul B).symm
    _ = (C * A) * B := by rw [hCA]
    _ = C * (A * B) := Matrix.mul_assoc C A B
    _ = C * 1 := by rw [hAB]
    _ = C := Matrix.mul_one C

private theorem divSeven_zero (h : (7 : ℤ_[7]) ∣ (0 : ℤ_[7])) : divSeven h = 0 := by
  have h1 := seven_mul_divSeven h
  exact (mul_eq_zero.mp h1).resolve_left seven_ne_zero_padicInt

private theorem divSeven_add {x y : ℤ_[7]} (hx : (7 : ℤ_[7]) ∣ x) (hy : (7 : ℤ_[7]) ∣ y)
    (hxy : (7 : ℤ_[7]) ∣ x + y) : divSeven hxy = divSeven hx + divSeven hy := by
  have h1 : (7 : ℤ_[7]) * divSeven hxy = (7 : ℤ_[7]) * (divSeven hx + divSeven hy) := by
    rw [seven_mul_divSeven, mul_add, seven_mul_divSeven, seven_mul_divSeven]
  exact mul_left_cancel₀ seven_ne_zero_padicInt h1

/-- Exact 7-adic Mordell-Weil coordinate homomorphism `aCoords : Pic0 ℚ →+ (Fin 3 → ℤ_[7])`,
satisfying `aCoords D₁ = ![1, 0, 0]`, `aCoords D₂ = ![0, 1, 0]`, `aCoords D₄ = ![0, 0, 1]`. -/
noncomputable def aCoords : Stage2.Pic0 ℚ →+ (Fin 3 → ℤ_[7]) where
  toFun x := (fun i => divSeven (seven_dvd_log7Pic0 x i)) ᵥ* trueLog7BasisMatDiv7Inv
  map_zero' := by
    have h0 : (fun i => divSeven (seven_dvd_log7Pic0 0 i)) = 0 := by
      funext i; simp only [Pi.zero_apply]
      have hz : log7Pic0 0 i = 0 := by rw [map_zero]; rfl
      have h1 : (7 : ℤ_[7]) * divSeven (seven_dvd_log7Pic0 0 i) = 0 := by
        rw [seven_mul_divSeven, hz]
      exact (mul_eq_zero.mp h1).resolve_left seven_ne_zero_padicInt
    rw [h0, Matrix.zero_vecMul]
  map_add' x y := by
    have hadd : (fun i => divSeven (seven_dvd_log7Pic0 (x + y) i)) =
        (fun i => divSeven (seven_dvd_log7Pic0 x i)) + (fun i => divSeven (seven_dvd_log7Pic0 y i)) := by
      funext i; simp only [Pi.add_apply]
      have h1 : (7 : ℤ_[7]) * divSeven (seven_dvd_log7Pic0 (x + y) i) =
          (7 : ℤ_[7]) * (divSeven (seven_dvd_log7Pic0 x i) + divSeven (seven_dvd_log7Pic0 y i)) := by
        rw [seven_mul_divSeven, map_add, Pi.add_apply, mul_add, seven_mul_divSeven, seven_mul_divSeven]
      exact mul_left_cancel₀ seven_ne_zero_padicInt h1
    rw [hadd, Matrix.add_vecMul]

theorem log7Pic0_eq_seven_mul_aCoords (x : Stage2.Pic0 ℚ) (i : Fin 3) :
    log7Pic0 x i = 7 * (aCoords x ᵥ* trueLog7BasisMatDiv7) i := by
  change log7Pic0 x i = 7 * (((fun j => divSeven (seven_dvd_log7Pic0 x j)) ᵥ*
    trueLog7BasisMatDiv7Inv) ᵥ* trueLog7BasisMatDiv7) i
  rw [Matrix.vecMul_vecMul, trueLog7BasisMatDiv7_inv_mul, Matrix.vecMul_one, seven_mul_divSeven]

theorem aCoords_D1 : aCoords (Stage2.D1_pic0 ℚ) = ![1, 0, 0] := by
  have hrow : (fun i => divSeven (seven_dvd_log7Pic0 (Stage2.D1_pic0 ℚ) i)) =
      trueLog7BasisMatDiv7 0 := by
    funext i
    have h1 : (7 : ℤ_[7]) * divSeven (seven_dvd_log7Pic0 (Stage2.D1_pic0 ℚ) i) =
        (7 : ℤ_[7]) * trueLog7BasisMatDiv7 0 i := by
      rw [seven_mul_divSeven]; exact (seven_mul_divSeven (seven_dvd_trueLog7BasisMat 0 i)).symm
    exact mul_left_cancel₀ seven_ne_zero_padicInt h1
  funext j
  change ((fun i => divSeven (seven_dvd_log7Pic0 (Stage2.D1_pic0 ℚ) i)) ᵥ* trueLog7BasisMatDiv7Inv) j = _
  rw [hrow]
  have hm := congrFun (congrFun trueLog7BasisMatDiv7_mul_inv 0) j
  change (trueLog7BasisMatDiv7 0 ᵥ* trueLog7BasisMatDiv7Inv) j = (1 : Matrix (Fin 3) (Fin 3) ℤ_[7]) 0 j at hm
  rw [hm]; fin_cases j <;> simp [Matrix.one_apply]

theorem aCoords_D2 : aCoords (Stage2.D2_pic0 ℚ) = ![0, 1, 0] := by
  have hrow : (fun i => divSeven (seven_dvd_log7Pic0 (Stage2.D2_pic0 ℚ) i)) =
      trueLog7BasisMatDiv7 1 := by
    funext i
    have h1 : (7 : ℤ_[7]) * divSeven (seven_dvd_log7Pic0 (Stage2.D2_pic0 ℚ) i) =
        (7 : ℤ_[7]) * trueLog7BasisMatDiv7 1 i := by
      rw [seven_mul_divSeven]; exact (seven_mul_divSeven (seven_dvd_trueLog7BasisMat 1 i)).symm
    exact mul_left_cancel₀ seven_ne_zero_padicInt h1
  funext j
  change ((fun i => divSeven (seven_dvd_log7Pic0 (Stage2.D2_pic0 ℚ) i)) ᵥ* trueLog7BasisMatDiv7Inv) j = _
  rw [hrow]
  have hm := congrFun (congrFun trueLog7BasisMatDiv7_mul_inv 1) j
  change (trueLog7BasisMatDiv7 1 ᵥ* trueLog7BasisMatDiv7Inv) j = (1 : Matrix (Fin 3) (Fin 3) ℤ_[7]) 1 j at hm
  rw [hm]; fin_cases j <;> simp [Matrix.one_apply]

theorem aCoords_D4 : aCoords (Stage2.D4_pic0 ℚ) = ![0, 0, 1] := by
  have hrow : (fun i => divSeven (seven_dvd_log7Pic0 (Stage2.D4_pic0 ℚ) i)) =
      trueLog7BasisMatDiv7 2 := by
    funext i
    have h1 : (7 : ℤ_[7]) * divSeven (seven_dvd_log7Pic0 (Stage2.D4_pic0 ℚ) i) =
        (7 : ℤ_[7]) * trueLog7BasisMatDiv7 2 i := by
      rw [seven_mul_divSeven]; exact (seven_mul_divSeven (seven_dvd_trueLog7BasisMat 2 i)).symm
    exact mul_left_cancel₀ seven_ne_zero_padicInt h1
  funext j
  change ((fun i => divSeven (seven_dvd_log7Pic0 (Stage2.D4_pic0 ℚ) i)) ᵥ* trueLog7BasisMatDiv7Inv) j = _
  rw [hrow]
  have hm := congrFun (congrFun trueLog7BasisMatDiv7_mul_inv 2) j
  change (trueLog7BasisMatDiv7 2 ᵥ* trueLog7BasisMatDiv7Inv) j = (1 : Matrix (Fin 3) (Fin 3) ℤ_[7]) 2 j at hm
  rw [hm]; fin_cases j <;> simp [Matrix.one_apply]

/-! ## Section 4: Master Mod-`7^5` Pairing Theorem for Rational Point Differences -/

/-- Precomputed concrete mod-`7^5` list tables for `D1, D2, D4` (indexed by `Fin 3`). -/
def chainFSteps5 (idx : Fin 3) (k : Fin 14) : List ℕ :=
  match idx with
  | 0 => ((![step0CertD1, step1CertD1, step2CertD1, step3CertD1, step4CertD1,
      step5CertD1, step6CertD1, step7CertD1, step8CertD1, step9CertD1,
      step10CertD1, step11CertD1, step12CertD1, step13CertD1] : Fin 14 → KmFlipCert) k).fVec5
  | 1 => ((![step0CertD2, step1CertD2, step2CertD2, step3CertD2, step4CertD2,
      step5CertD2, step6CertD2, step7CertD2, step8CertD2, step9CertD2,
      step10CertD2, step11CertD2, step12CertD2, step13CertD2] : Fin 14 → KmFlipCert) k).fVec5
  | 2 => ((![step0CertD4, step1CertD4, step2CertD4, step3CertD4, step4CertD4,
      step5CertD4, step6CertD4, step7CertD4, step8CertD4, step9CertD4,
      step10CertD4, step11CertD4, step12CertD4, step13CertD4] : Fin 14 → KmFlipCert) k).fVec5

def chainFWA5 (idx : Fin 3) : List ℕ :=
  match idx with
  | 0 => rcACertD1.fW_5 step13CertD1.Bflip_5
  | 1 => rcACertD2.fW_5 step13CertD2.Bflip_5
  | 2 => rcACertD4.fW_5 step13CertD4.Bflip_5

def chainFWB5 (idx : Fin 3) : List ℕ :=
  match idx with
  | 0 => rcBCertD1.fW_5 step13CertD1.Bflip_5
  | 1 => rcBCertD2.fW_5 step13CertD2.Bflip_5
  | 2 => rcBCertD4.fW_5 step13CertD4.Bflip_5

def chainCA (idx : Fin 3) (r : Fin 3) : ℕ :=
  match idx, r with
  | 0, 0 => rcACertD1.c0 | 0, 1 => rcACertD1.c1 | 0, 2 => rcACertD1.c2
  | 1, 0 => rcACertD2.c0 | 1, 1 => rcACertD2.c1 | 1, 2 => rcACertD2.c2
  | 2, 0 => rcACertD4.c0 | 2, 1 => rcACertD4.c1 | 2, 2 => rcACertD4.c2

def chainCB (idx : Fin 3) (s : Fin 3) : ℕ :=
  match idx, s with
  | 0, 0 => rcBCertD1.c0 | 0, 1 => rcBCertD1.c1 | 0, 2 => rcBCertD1.c2
  | 1, 0 => rcBCertD2.c0 | 1, 1 => rcBCertD2.c1 | 1, 2 => rcBCertD2.c2
  | 2, 0 => rcBCertD4.c0 | 2, 1 => rcBCertD4.c1 | 2, 2 => rcBCertD4.c2

def diskB3B (s : Fin 3) : Disk11 :=
  match s with
  | 0 => .V0 | 1 => .V1 | 2 => .V2

/-- Computable mod-`7^5` value of `pairTinyList L_A(iD) L_B(iE)`. -/
def pairTinyMod5 (iD iE : Fin 3) : ZMod (7 ^ 5) :=
  ∑ r : Fin 3, ∑ s : Fin 3,
    ModBiv4.evalDoubleInt5 (bidiff4_AB r s) 0 (chainCA iD r : ZMod (7 ^ 5)) 0 (chainCB iE s : ZMod (7 ^ 5))

/-- Computable mod-`7^5` value of `log7 (evalDiv uChainA(iD) (tinyDiv L_B(iE)))`. -/
def logChainAOnB5 (iD iE : Fin 3) : ZMod (7 ^ 5) :=
  ∑ s : Fin 3, chainALogDisk5 (chainFSteps5 iD) (chainFWA5 iD) (diskB3B s) (chainCB iE s)

/-- Computable mod-`7^5` value of `log7 (evalDiv (L1/L0) (tinyDiv L_B(iE)))`. -/
def logL10OnB5 (iE : Fin 3) : ZMod (7 ^ 5) :=
  ∑ s : Fin 3, log7RatioDiskDiff5 1 L1_list5 L0_list5 (diskB3B s) (chainCB iE s)

/-- Computable mod-`7^5` value of `log7 (evalDiv g_rel (tinyDiv L_B(iE)))`. -/
def logGrelOnB5 (iE : Fin 3) : ZMod (7 ^ 5) :=
  ∑ s : Fin 3, log7RatioDiskDiff5 2 gRelNum_list5 gRelDen_list5 (diskB3B s) (chainCB iE s)

private noncomputable def basisTinyA (iD : Fin 3) : List (Disk11 × ℤ_[7] × ℤ_[7]) :=
  match iD with
  | 0 => [(.P1, 0, chainResultD1.mA0), (.P2, 0, chainResultD1.mA1), (.P3, 0, chainResultD1.mA2)]
  | 1 => [(.P1, 0, chainResultD2.mA0), (.P2, 0, chainResultD2.mA1), (.P3, 0, chainResultD2.mA2)]
  | 2 => [(.P1, 0, chainResultD4.mA0), (.P2, 0, chainResultD4.mA1), (.P3, 0, chainResultD4.mA2)]

private noncomputable def basisTinyB (iE : Fin 3) : List (Disk11 × ℤ_[7] × ℤ_[7]) :=
  match iE with
  | 0 => [(.V0, 0, chainResultD1.mB0), (.V1, 0, chainResultD1.mB1), (.V2, 0, chainResultD1.mB2)]
  | 1 => [(.V0, 0, chainResultD2.mB0), (.V1, 0, chainResultD2.mB1), (.V2, 0, chainResultD2.mB2)]
  | 2 => [(.V0, 0, chainResultD4.mB0), (.V1, 0, chainResultD4.mB1), (.V2, 0, chainResultD4.mB2)]

private noncomputable def basisUChainA (iD : Fin 3) : (Stage2.QfFuncField ℚ_[7])ˣ :=
  match iD with
  | 0 => chainResultD1.uChainA
  | 1 => chainResultD2.uChainA
  | 2 => chainResultD4.uChainA

private noncomputable def basisUChainB (iE : Fin 3) : (Stage2.QfFuncField ℚ_[7])ˣ :=
  match iE with
  | 0 => chainResultD1.uChainB
  | 1 => chainResultD2.uChainB
  | 2 => chainResultD4.uChainB

private noncomputable def basisDivQ7 (idx : Fin 3) : Stage2.Div ℚ_[7] :=
  match idx with
  | 0 => Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℚ_[7])) 1 - Finsupp.single (Stage2.Place.inf .P0) 1
  | 1 => Finsupp.single (Stage2.ptPlace (Stage2.P2_pt ℚ_[7])) 1 - Finsupp.single (Stage2.Place.inf .P0) 1
  | 2 => Finsupp.single (Stage2.ptPlace (Stage2.P4_pt ℚ_[7])) 1 - Finsupp.single (Stage2.Place.inf .P0) 1

private theorem basis_decompA (idx : Fin 3) :
    659 • basisDivQ7 idx = tinyDiv (basisTinyA idx) + Stage2.divFuncRaw (uL10Q7 ^ (659 : ℕ) * basisUChainA idx) := by
  fin_cases idx
  · simpa [basisDivQ7, basisTinyA, basisUChainA, ChainReadoutResult.uChainA, uL10Q7, pt_P1_Q7_eq, mul_assoc] using
      chainResultD1.hdecompA
  · simpa [basisDivQ7, basisTinyA, basisUChainA, ChainReadoutResult.uChainA, uL10Q7, pt_P2_Q7_eq, mul_assoc] using
      chainResultD2.hdecompA
  · simpa [basisDivQ7, basisTinyA, basisUChainA, ChainReadoutResult.uChainA, uL10Q7, pt_P4_Q7_eq, mul_assoc] using
      chainResultD4.hdecompA

private theorem basis_decompB (idx : Fin 3) :
    659 • basisDivQ7 idx = tinyDiv (basisTinyB idx) + Stage2.divFuncRaw (uL10Q7 ^ (659 : ℕ) * basisUChainB idx) := by
  fin_cases idx
  · simpa [basisDivQ7, basisTinyB, basisUChainB, ChainReadoutResult.uChainB, uL10Q7, pt_P1_Q7_eq, mul_assoc] using
      chainResultD1.hdecompB
  · simpa [basisDivQ7, basisTinyB, basisUChainB, ChainReadoutResult.uChainB, uL10Q7, pt_P2_Q7_eq, mul_assoc] using
      chainResultD2.hdecompB
  · simpa [basisDivQ7, basisTinyB, basisUChainB, ChainReadoutResult.uChainB, uL10Q7, pt_P4_Q7_eq, mul_assoc] using
      chainResultD4.hdecompB

private theorem basisTinyA_disks (iD : Fin 3) {t : Disk11 × ℤ_[7] × ℤ_[7]} (ht : t ∈ basisTinyA iD) :
    t.1 = .P1 ∨ t.1 = .P2 ∨ t.1 = .P3 := by
  fin_cases iD
  all_goals
    simp only [basisTinyA, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp

private theorem basisTinyB_disks (iE : Fin 3) {t : Disk11 × ℤ_[7] × ℤ_[7]} (ht : t ∈ basisTinyB iE) :
    t.1 = .V0 ∨ t.1 = .V1 ∨ t.1 = .V2 := by
  fin_cases iE
  all_goals
    simp only [basisTinyB, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp

private theorem basisTinyA_disj_B (iD iE : Fin 3) :
    ∀ t₁ ∈ basisTinyA iD, ∀ t₂ ∈ basisTinyB iE, t₂.1 ≠ t₁.1 := by
  intro t₁ h1 t₂ h2
  rcases basisTinyA_disks iD h1 with h1' | h1' | h1' <;>
    rcases basisTinyB_disks iE h2 with h2' | h2' | h2' <;>
    rw [h1', h2'] <;> decide

private theorem toZModPow5_pairTiny_basis (iD iE : Fin 3) :
    PadicInt.toZModPow 5 (pairTinyList (basisTinyA iD) (basisTinyB iE) (basisTinyA_disj_B iD iE)) =
      pairTinyMod5 iD iE := by
  have h3x3 : ∀ (a0 a1 a2 b0 b1 b2 : ℤ_[7]) (ca0 ca1 ca2 cb0 cb1 cb2 : ℕ),
      PadicInt.toZModPow 4 a0 = ca0 → PadicInt.toZModPow 4 a1 = ca1 → PadicInt.toZModPow 4 a2 = ca2 →
      PadicInt.toZModPow 4 b0 = cb0 → PadicInt.toZModPow 4 b1 = cb1 → PadicInt.toZModPow 4 b2 = cb2 →
      ∀ hd : ∀ t₁ ∈ [(Disk11.P1, 0, a0), (Disk11.P2, 0, a1), (Disk11.P3, 0, a2)],
             ∀ t₂ ∈ [(Disk11.V0, 0, b0), (Disk11.V1, 0, b1), (Disk11.V2, 0, b2)], t₂.1 ≠ t₁.1,
      PadicInt.toZModPow 5 (pairTinyList [(Disk11.P1, 0, a0), (Disk11.P2, 0, a1), (Disk11.P3, 0, a2)]
        [(Disk11.V0, 0, b0), (Disk11.V1, 0, b1), (Disk11.V2, 0, b2)] hd) =
        ∑ r : Fin 3, ∑ s : Fin 3,
          ModBiv4.evalDoubleInt5 (bidiff4_AB r s) 0 ((![ca0, ca1, ca2] r : ℕ) : ZMod (7 ^ 5))
            0 ((![cb0, cb1, cb2] s : ℕ) : ZMod (7 ^ 5)) := by
    intro a0 a1 a2 b0 b1 b2 ca0 ca1 ca2 cb0 cb1 cb2 ha0 ha1 ha2 hb0 hb1 hb2 hd
    simp only [pairTinyList, pairTinySingle, add_zero, map_add,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha0 hb0,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha0 hb1,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha0 hb2,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha1 hb0,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha1 hb1,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha1 hb2,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha2 hb0,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha2 hb1,
      toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha2 hb2,
      toModBiv4_bidiffBivPS_P1_V0, toModBiv4_bidiffBivPS_P1_V1, toModBiv4_bidiffBivPS_P1_V2,
      toModBiv4_bidiffBivPS_P2_V0, toModBiv4_bidiffBivPS_P2_V1, toModBiv4_bidiffBivPS_P2_V2,
      toModBiv4_bidiffBivPS_P3_V0, toModBiv4_bidiffBivPS_P3_V1, toModBiv4_bidiffBivPS_P3_V2,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  fin_cases iD <;> fin_cases iE <;>
    simpa [basisTinyA, basisTinyB, pairTinyMod5, chainCA, chainCB, Fin.sum_univ_three] using
      h3x3 _ _ _ _ _ _ _ _ _ _ _ _
        (by first | exact chainResultD1.hmA0 | exact chainResultD2.hmA0 | exact chainResultD4.hmA0)
        (by first | exact chainResultD1.hmA1 | exact chainResultD2.hmA1 | exact chainResultD4.hmA1)
        (by first | exact chainResultD1.hmA2 | exact chainResultD2.hmA2 | exact chainResultD4.hmA2)
        (by first | exact chainResultD1.hmB0 | exact chainResultD2.hmB0 | exact chainResultD4.hmB0)
        (by first | exact chainResultD1.hmB1 | exact chainResultD2.hmB1 | exact chainResultD4.hmB1)
        (by first | exact chainResultD1.hmB2 | exact chainResultD2.hmB2 | exact chainResultD4.hmB2)
        _

-- Universal unit-mod-7 checks on `{V0, V1, V2}` (checked once by `decide +kernel`!)
private theorem unit_mod7_u0_cube_B (s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 6 u0_cube_list5 (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> decide +kernel

private theorem unit_mod7_uqA_B (s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 4 uqA_list5 (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> decide +kernel

private theorem unit_mod7_L1_B (s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 1 L1_list5 (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> decide +kernel

private theorem unit_mod7_L0_B (s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 1 L0_list5 (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> decide +kernel

private theorem unit_mod7_gRelNum_B (s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 2 gRelNum_list5 (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> decide +kernel

private theorem unit_mod7_gRelDen_B (s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 2 gRelDen_list5 (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> decide +kernel

private theorem unit_mod7_fSteps_B (iD : Fin 3) (k : Fin 14) (s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 6 (chainFSteps5 iD k) (diskB3B s)).c0 ≠ 0 := by
  fin_cases iD <;> fin_cases s <;> fin_cases k <;> decide +kernel

private theorem unit_mod7_fWA_B (iD : Fin 3) (s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 4 (chainFWA5 iD) (diskB3B s)).c0 ≠ 0 := by
  fin_cases iD <;> fin_cases s <;> decide +kernel

private theorem toZModPow5_log7_uChainA_on_basisB (iD iE : Fin 3) :
    (∀ v ∈ (tinyDiv (basisTinyB iE)).support, Stage2.ordAt v (basisUChainA iD) = 0) ∧
    PadicInt.toZModPow 5 (log7 (Stage2.evalDiv (basisUChainA iD) (tinyDiv (basisTinyB iE)))) =
      logChainAOnB5 iD iE := by
  have hgen : ∀ {px py pz : ℤ} {hne hQ fSteps5 fWA5 fWB5 cA0 cA1 cA2 cB0 cB1 cB2}
      (res : ChainReadoutResult px py pz hne hQ fSteps5 fWA5 fWB5 cA0 cA1 cA2 cB0 cB1 cB2)
      (b0 b1 b2 : ℤ_[7]) (cb0 cb1 cb2 : ℕ)
      (hb0 : PadicInt.toZModPow 4 b0 = cb0) (hb1 : PadicInt.toZModPow 4 b1 = cb1) (hb2 : PadicInt.toZModPow 4 b2 = cb2)
      (hfu : ∀ s : Fin 3, ∀ k : Fin 14, ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 6 (fSteps5 k) (diskB3B s)).c0 ≠ 0)
      (hWAu : ∀ s : Fin 3, ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 4 fWA5 (diskB3B s)).c0 ≠ 0),
      (∀ v ∈ (tinyDiv [(.V0, 0, b0), (.V1, 0, b1), (.V2, 0, b2)]).support, Stage2.ordAt v res.uChainA = 0) ∧
      PadicInt.toZModPow 5 (log7 (Stage2.evalDiv res.uChainA (tinyDiv [(.V0, 0, b0), (.V1, 0, b1), (.V2, 0, b2)]))) =
        chainALogDisk5 fSteps5 fWA5 .V0 cb0 + chainALogDisk5 fSteps5 fWA5 .V1 cb1 + chainALogDisk5 fSteps5 fWA5 .V2 cb2 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ res b0 b1 b2 cb0 cb1 cb2 hb0 hb1 hb2 hfu hWAu
    have h0 := toZModPow5_log7_evalDiv_uChainA_tiny1 res .V0 hb0 (hfu 0) (unit_mod7_u0_cube_B 0) (hWAu 0) (unit_mod7_uqA_B 0)
    have h1 := toZModPow5_log7_evalDiv_uChainA_tiny1 res .V1 hb1 (hfu 1) (unit_mod7_u0_cube_B 1) (hWAu 1) (unit_mod7_uqA_B 1)
    have h2 := toZModPow5_log7_evalDiv_uChainA_tiny1 res .V2 hb2 (hfu 2) (unit_mod7_u0_cube_B 2) (hWAu 2) (unit_mod7_uqA_B 2)
    have hsp : tinyDiv [(.V0, 0, b0), (.V1, 0, b1), (.V2, 0, b2)] =
        tinyDiv [(.V0, 0, b0)] + (tinyDiv [(.V1, 0, b1)] + tinyDiv [(.V2, 0, b2)]) := by
      simp [tinyDiv]
    have hord12 : ∀ v ∈ (tinyDiv [(.V1, 0, b1)] + tinyDiv [(.V2, 0, b2)]).support, Stage2.ordAt v res.uChainA = 0 := by
      intro v hv
      rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
      · exact h1.1 v hv1
      · exact h2.1 v hv2
    refine ⟨fun v hv => by
      rw [hsp] at hv
      rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv0 | hv12
      · exact h0.1 v hv0
      · exact hord12 v hv12, ?_⟩
    rw [hsp, log7_evalDiv_add h0.1 hord12, log7_evalDiv_add h1.1 h2.1, map_add, map_add, h0.2, h1.2, h2.2,
      ← add_assoc]
  have hlog_eq : ∀ iD iE : Fin 3, logChainAOnB5 iD iE =
      chainALogDisk5 (chainFSteps5 iD) (chainFWA5 iD) .V0 (chainCB iE 0) +
      chainALogDisk5 (chainFSteps5 iD) (chainFWA5 iD) .V1 (chainCB iE 1) +
      chainALogDisk5 (chainFSteps5 iD) (chainFWA5 iD) .V2 (chainCB iE 2) := fun iD iE => by
    unfold logChainAOnB5; rw [Fin.sum_univ_three]; rfl
  rw [hlog_eq iD iE]
  fin_cases iD <;> fin_cases iE
  · exact hgen chainResultD1 _ _ _ _ _ _ chainResultD1.hmB0 chainResultD1.hmB1 chainResultD1.hmB2
      (fun s k => unit_mod7_fSteps_B 0 k s) (fun s => unit_mod7_fWA_B 0 s)
  · exact hgen chainResultD1 _ _ _ _ _ _ chainResultD2.hmB0 chainResultD2.hmB1 chainResultD2.hmB2
      (fun s k => unit_mod7_fSteps_B 0 k s) (fun s => unit_mod7_fWA_B 0 s)
  · exact hgen chainResultD1 _ _ _ _ _ _ chainResultD4.hmB0 chainResultD4.hmB1 chainResultD4.hmB2
      (fun s k => unit_mod7_fSteps_B 0 k s) (fun s => unit_mod7_fWA_B 0 s)
  · exact hgen chainResultD2 _ _ _ _ _ _ chainResultD1.hmB0 chainResultD1.hmB1 chainResultD1.hmB2
      (fun s k => unit_mod7_fSteps_B 1 k s) (fun s => unit_mod7_fWA_B 1 s)
  · exact hgen chainResultD2 _ _ _ _ _ _ chainResultD2.hmB0 chainResultD2.hmB1 chainResultD2.hmB2
      (fun s k => unit_mod7_fSteps_B 1 k s) (fun s => unit_mod7_fWA_B 1 s)
  · exact hgen chainResultD2 _ _ _ _ _ _ chainResultD4.hmB0 chainResultD4.hmB1 chainResultD4.hmB2
      (fun s k => unit_mod7_fSteps_B 1 k s) (fun s => unit_mod7_fWA_B 1 s)
  · exact hgen chainResultD4 _ _ _ _ _ _ chainResultD1.hmB0 chainResultD1.hmB1 chainResultD1.hmB2
      (fun s k => unit_mod7_fSteps_B 2 k s) (fun s => unit_mod7_fWA_B 2 s)
  · exact hgen chainResultD4 _ _ _ _ _ _ chainResultD2.hmB0 chainResultD2.hmB1 chainResultD2.hmB2
      (fun s k => unit_mod7_fSteps_B 2 k s) (fun s => unit_mod7_fWA_B 2 s)
  · exact hgen chainResultD4 _ _ _ _ _ _ chainResultD4.hmB0 chainResultD4.hmB1 chainResultD4.hmB2
      (fun s k => unit_mod7_fSteps_B 2 k s) (fun s => unit_mod7_fWA_B 2 s)

private theorem toZModPow5_log7_uL10_on_basisB (iE : Fin 3) :
    (∀ v ∈ (tinyDiv (basisTinyB iE)).support, Stage2.ordAt v uL10Q7 = 0) ∧
    PadicInt.toZModPow 5 (log7 (Stage2.evalDiv uL10Q7 (tinyDiv (basisTinyB iE)))) = logL10OnB5 iE := by
  have hL1_ne : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L1_V1 ℤ_[7]) ≠ 0 := by rw [L1_Q7_eq]; exact L1_V1_Q7_ne_zero
  have hL0_ne : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L0_V1 ℤ_[7]) ≠ 0 := by rw [L0_Q7_eq]; exact L0_V1_Q7_ne_zero
  have hu_eq : uL10Q7 =
      Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L1_V1 ℤ_[7])) hL1_ne /
      Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L0_V1 ℤ_[7])) hL0_ne := by
    unfold uL10Q7
    exact congrArg₂ (· / ·) (toFuncFieldUnit_congr L1_Q7_eq.symm _ hL1_ne)
      (toFuncFieldUnit_congr L0_Q7_eq.symm _ hL0_ne)
  have hgen : ∀ (b0 b1 b2 : ℤ_[7]) (cb0 cb1 cb2 : ℕ),
      PadicInt.toZModPow 4 b0 = cb0 → PadicInt.toZModPow 4 b1 = cb1 → PadicInt.toZModPow 4 b2 = cb2 →
      (∀ v ∈ (tinyDiv [(.V0, 0, b0), (.V1, 0, b1), (.V2, 0, b2)]).support, Stage2.ordAt v uL10Q7 = 0) ∧
      PadicInt.toZModPow 5 (log7 (Stage2.evalDiv uL10Q7 (tinyDiv [(.V0, 0, b0), (.V1, 0, b1), (.V2, 0, b2)]))) =
        log7RatioDiskDiff5 1 L1_list5 L0_list5 .V0 cb0 + log7RatioDiskDiff5 1 L1_list5 L0_list5 .V1 cb1 +
          log7RatioDiskDiff5 1 L1_list5 L0_list5 .V2 cb2 := by
    intro b0 b1 b2 cb0 cb1 cb2 hb0 hb1 hb2
    rw [hu_eq]
    have h0 := toZModPow5_log7_evalDiv_ratio_tiny1 L1_mod5 L0_mod5 hL1_ne hL0_ne .V0 hb0 (unit_mod7_L1_B 0) (unit_mod7_L0_B 0)
    have h1 := toZModPow5_log7_evalDiv_ratio_tiny1 L1_mod5 L0_mod5 hL1_ne hL0_ne .V1 hb1 (unit_mod7_L1_B 1) (unit_mod7_L0_B 1)
    have h2 := toZModPow5_log7_evalDiv_ratio_tiny1 L1_mod5 L0_mod5 hL1_ne hL0_ne .V2 hb2 (unit_mod7_L1_B 2) (unit_mod7_L0_B 2)
    have hsp : tinyDiv [(.V0, 0, b0), (.V1, 0, b1), (.V2, 0, b2)] =
        tinyDiv [(.V0, 0, b0)] + (tinyDiv [(.V1, 0, b1)] + tinyDiv [(.V2, 0, b2)]) := by simp [tinyDiv]
    have hord12 : ∀ v ∈ (tinyDiv [(.V1, 0, b1)] + tinyDiv [(.V2, 0, b2)]).support, Stage2.ordAt v _ = 0 := fun v hv => by
      rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
      · exact h1.1 v hv1
      · exact h2.1 v hv2
    refine ⟨fun v hv => by
      rw [hsp] at hv
      rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv0 | hv12
      · exact h0.1 v hv0
      · exact hord12 v hv12, ?_⟩
    rw [hsp, log7_evalDiv_add h0.1 hord12, log7_evalDiv_add h1.1 h2.1, map_add, map_add, h0.2, h1.2, h2.2]; ring
  fin_cases iE
  · simpa [basisTinyB, logL10OnB5, chainCB, diskB3B, Fin.sum_univ_three, add_assoc] using
      hgen _ _ _ _ _ _ chainResultD1.hmB0 chainResultD1.hmB1 chainResultD1.hmB2
  · simpa [basisTinyB, logL10OnB5, chainCB, diskB3B, Fin.sum_univ_three, add_assoc] using
      hgen _ _ _ _ _ _ chainResultD2.hmB0 chainResultD2.hmB1 chainResultD2.hmB2
  · simpa [basisTinyB, logL10OnB5, chainCB, diskB3B, Fin.sum_univ_three, add_assoc] using
      hgen _ _ _ _ _ _ chainResultD4.hmB0 chainResultD4.hmB1 chainResultD4.hmB2

private theorem toZModPow5_log7_gRel_on_basisB (iE : Fin 3) :
    (∀ v ∈ (tinyDiv (basisTinyB iE)).support, Stage2.ordAt v gRelUnitQ7 = 0) ∧
    PadicInt.toZModPow 5 (log7 (Stage2.evalDiv gRelUnitQ7 (tinyDiv (basisTinyB iE)))) = logGrelOnB5 iE := by
  have hgen : ∀ (b0 b1 b2 : ℤ_[7]) (cb0 cb1 cb2 : ℕ),
      PadicInt.toZModPow 4 b0 = cb0 → PadicInt.toZModPow 4 b1 = cb1 → PadicInt.toZModPow 4 b2 = cb2 →
      (∀ v ∈ (tinyDiv [(.V0, 0, b0), (.V1, 0, b1), (.V2, 0, b2)]).support, Stage2.ordAt v gRelUnitQ7 = 0) ∧
      PadicInt.toZModPow 5 (log7 (Stage2.evalDiv gRelUnitQ7 (tinyDiv [(.V0, 0, b0), (.V1, 0, b1), (.V2, 0, b2)]))) =
        log7RatioDiskDiff5 2 gRelNum_list5 gRelDen_list5 .V0 cb0 +
        log7RatioDiskDiff5 2 gRelNum_list5 gRelDen_list5 .V1 cb1 +
        log7RatioDiskDiff5 2 gRelNum_list5 gRelDen_list5 .V2 cb2 := by
    intro b0 b1 b2 cb0 cb1 cb2 hb0 hb1 hb2
    unfold gRelUnitQ7
    have h0 := toZModPow5_log7_evalDiv_ratio_tiny1 gRelNum_mod5 gRelDen_mod5 gRelNum_Q7_ne gRelDen_Q7_ne .V0 hb0 (unit_mod7_gRelNum_B 0) (unit_mod7_gRelDen_B 0)
    have h1 := toZModPow5_log7_evalDiv_ratio_tiny1 gRelNum_mod5 gRelDen_mod5 gRelNum_Q7_ne gRelDen_Q7_ne .V1 hb1 (unit_mod7_gRelNum_B 1) (unit_mod7_gRelDen_B 1)
    have h2 := toZModPow5_log7_evalDiv_ratio_tiny1 gRelNum_mod5 gRelDen_mod5 gRelNum_Q7_ne gRelDen_Q7_ne .V2 hb2 (unit_mod7_gRelNum_B 2) (unit_mod7_gRelDen_B 2)
    have hsp : tinyDiv [(.V0, 0, b0), (.V1, 0, b1), (.V2, 0, b2)] =
        tinyDiv [(.V0, 0, b0)] + (tinyDiv [(.V1, 0, b1)] + tinyDiv [(.V2, 0, b2)]) := by simp [tinyDiv]
    have hord12 : ∀ v ∈ (tinyDiv [(.V1, 0, b1)] + tinyDiv [(.V2, 0, b2)]).support, Stage2.ordAt v _ = 0 := fun v hv => by
      rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
      · exact h1.1 v hv1
      · exact h2.1 v hv2
    refine ⟨fun v hv => by
      rw [hsp] at hv
      rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv0 | hv12
      · exact h0.1 v hv0
      · exact hord12 v hv12, ?_⟩
    rw [hsp, log7_evalDiv_add h0.1 hord12, log7_evalDiv_add h1.1 h2.1, map_add, map_add, h0.2, h1.2, h2.2]; ring
  fin_cases iE
  · simpa [basisTinyB, logGrelOnB5, chainCB, diskB3B, Fin.sum_univ_three, add_assoc] using
      hgen _ _ _ _ _ _ chainResultD1.hmB0 chainResultD1.hmB1 chainResultD1.hmB2
  · simpa [basisTinyB, logGrelOnB5, chainCB, diskB3B, Fin.sum_univ_three, add_assoc] using
      hgen _ _ _ _ _ _ chainResultD2.hmB0 chainResultD2.hmB1 chainResultD2.hmB2
  · simpa [basisTinyB, logGrelOnB5, chainCB, diskB3B, Fin.sum_univ_three, add_assoc] using
      hgen _ _ _ _ _ _ chainResultD4.hmB0 chainResultD4.hmB1 chainResultD4.hmB2

/-- Rational points `P0..P4` indexed by `Fin 5` with exact integer coordinates. -/
def ratPtCoords (p : Fin 5) : ℤ × ℤ × ℤ :=
  match p with
  | 0 => (1, 0, 0) | 1 => (0, 1, 0) | 2 => (1, 1, 0) | 3 => (1, 0, 1) | 4 => (1, 1, 1)

noncomputable def ratPtQ (p : Fin 5) : Stage2.QfPoint ℚ :=
  match p with
  | 0 => Stage2.P0_pt ℚ | 1 => Stage2.P1_pt ℚ | 2 => Stage2.P2_pt ℚ
  | 3 => Stage2.P3_pt ℚ | 4 => Stage2.P4_pt ℚ

noncomputable def ratPtQ7 (p : Fin 5) : Stage2.QfPoint ℚ_[7] :=
  match p with
  | 0 => Stage2.P0_pt ℚ_[7] | 1 => Stage2.P1_pt ℚ_[7] | 2 => Stage2.P2_pt ℚ_[7]
  | 3 => Stage2.P3_pt ℚ_[7] | 4 => Stage2.P4_pt ℚ_[7]

private theorem mapPt_ratPt (p : Fin 5) :
    Stage2.mapPt (algebraMap ℚ ℚ_[7]) (ratPtQ p) = ratPtQ7 p := by
  fin_cases p
  · change Stage2.mapPt (algebraMap ℚ ℚ_[7]) (Stage2.P0_pt ℚ) = Stage2.P0_pt ℚ_[7]
    rw [Stage2.P0_pt, Stage2.P0_pt, Stage2.mapPt]
    change Stage2.mkPt (algebraMap ℚ ℚ_[7] 1) (algebraMap ℚ ℚ_[7] 0) (algebraMap ℚ ℚ_[7] 0) _ _ =
      Stage2.mkPt 1 0 0 _ _
    rw [Stage2.mkPt_eq_iff]
    exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  · exact Stage2.mapPt_P1 _
  · exact Stage2.mapPt_P2 _
  · exact Stage2.mapPt_P3 _
  · exact Stage2.mapPt_P4 _

private theorem ratPtQ_ne {a b : Fin 5} (hab : a ≠ b) :
    Stage2.ptPlace (ratPtQ a) ≠ Stage2.ptPlace (ratPtQ b) := by
  intro heq
  have hp := Stage2.ptPlace_injective ℚ heq
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
    (simp only [ratPtQ, Stage2.P0_pt, Stage2.P1_pt, Stage2.P2_pt, Stage2.P3_pt, Stage2.P4_pt,
      Stage2.mkPt_eq_iff] at hp; rcases hp with ⟨t, ht, h1, h2, h3⟩; exact ht (by linarith))

private def ratPtDisk (p : Fin 5) : Disk11 :=
  match p with | 0 => .P0 | 1 => .P1 | 2 => .P2 | 3 => .P3 | 4 => .P4

private theorem ratPtQ7_ne_diskB3B (p : Fin 5) (s : Fin 3) (m : ℤ_[7]) :
    Stage2.ptPlace (diskParamPt (diskB3B s) m) ≠ Stage2.ptPlace (ratPtQ7 p) := by
  intro heq
  have hred := congrArg redPt7 (Stage2.ptPlace_injective ℚ_[7] heq)
  rw [redPt7_diskParamPt] at hred
  have hred_int : ∀ (x y z : ℤ) (hQ : qfPoly (x : ℤ_[7]) (y : ℤ_[7]) (z : ℤ_[7]) = 0)
      (hprim : PadicInt.toZMod (x : ℤ_[7]) ≠ 0 ∨ PadicInt.toZMod (y : ℤ_[7]) ≠ 0 ∨ PadicInt.toZMod (z : ℤ_[7]) ≠ 0)
      (hne : ((x : ℤ_[7]) : ℚ_[7]) ≠ 0 ∨ ((y : ℤ_[7]) : ℚ_[7]) ≠ 0 ∨ ((z : ℤ_[7]) : ℚ_[7]) ≠ 0)
      (hQq : qfPoly ((x : ℤ_[7]) : ℚ_[7]) ((y : ℤ_[7]) : ℚ_[7]) ((z : ℤ_[7]) : ℚ_[7]) = 0)
      (Q : Disk11),
      ProjEq (x : ZMod 7) (y : ZMod 7) (z : ZMod 7) (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 →
      redPt7 (Stage2.mkPt ((x : ℤ_[7]) : ℚ_[7]) ((y : ℤ_[7]) : ℚ_[7]) ((z : ℤ_[7]) : ℚ_[7]) hne hQq) = diskPt7 Q := by
    intro x y z hQ hprim hne hQq Q hproj
    have h1 := Stage2.specPt_mkPt_primitive (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod hQ hprim
    dsimp only at h1
    change Stage2.specPt ℤ_[7] PadicInt.toZMod _ = diskPt7 Q
    rw [show Stage2.mkPt ((x : ℤ_[7]) : ℚ_[7]) ((y : ℤ_[7]) : ℚ_[7]) ((z : ℤ_[7]) : ℚ_[7]) hne hQq =
      Stage2.mkPt (algebraMap ℤ_[7] ℚ_[7] (x : ℤ_[7])) (algebraMap ℤ_[7] ℚ_[7] (y : ℤ_[7]))
        (algebraMap ℤ_[7] ℚ_[7] (z : ℤ_[7])) _ _ from rfl, h1, diskPt7, Stage2.mkPt_eq_iff]
    simpa only [map_intCast] using hproj
  have hred_p : redPt7 (ratPtQ7 p) = diskPt7 (ratPtDisk p) := by
    fin_cases p
    · have hp : ratPtQ7 0 = Stage2.mkPt (((1 : ℤ) : ℤ_[7]) : ℚ_[7]) (((0 : ℤ) : ℤ_[7]) : ℚ_[7]) (((0 : ℤ) : ℤ_[7]) : ℚ_[7])
          (by norm_num) (by unfold qfPoly; norm_num) := by
        rw [ratPtQ7, Stage2.P0_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩
      change redPt7 (ratPtQ7 0) = diskPt7 .P0
      rw [hp]; exact hred_int 1 0 0 (by unfold qfPoly; norm_num) (Or.inl (by simp)) _ _ .P0 ⟨1, by decide, by decide, by decide, by decide⟩
    · have hp : ratPtQ7 1 = Stage2.mkPt (((0 : ℤ) : ℤ_[7]) : ℚ_[7]) (((1 : ℤ) : ℤ_[7]) : ℚ_[7]) (((0 : ℤ) : ℤ_[7]) : ℚ_[7])
          (by norm_num) (by unfold qfPoly; norm_num) := by
        rw [ratPtQ7, Stage2.P1_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩
      change redPt7 (ratPtQ7 1) = diskPt7 .P1
      rw [hp]; exact hred_int 0 1 0 (by unfold qfPoly; norm_num) (Or.inr (Or.inl (by simp))) _ _ .P1 ⟨1, by decide, by decide, by decide, by decide⟩
    · have hp : ratPtQ7 2 = Stage2.mkPt (((1 : ℤ) : ℤ_[7]) : ℚ_[7]) (((1 : ℤ) : ℤ_[7]) : ℚ_[7]) (((0 : ℤ) : ℤ_[7]) : ℚ_[7])
          (by norm_num) (by unfold qfPoly; norm_num) := by
        rw [ratPtQ7, Stage2.P2_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩
      change redPt7 (ratPtQ7 2) = diskPt7 .P2
      rw [hp]; exact hred_int 1 1 0 (by unfold qfPoly; norm_num) (Or.inl (by simp)) _ _ .P2 ⟨1, by decide, by decide, by decide, by decide⟩
    · have hp : ratPtQ7 3 = Stage2.mkPt (((1 : ℤ) : ℤ_[7]) : ℚ_[7]) (((0 : ℤ) : ℤ_[7]) : ℚ_[7]) (((1 : ℤ) : ℤ_[7]) : ℚ_[7])
          (by norm_num) (by unfold qfPoly; norm_num) := by
        rw [ratPtQ7, Stage2.P3_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩
      change redPt7 (ratPtQ7 3) = diskPt7 .P3
      rw [hp]; exact hred_int 1 0 1 (by unfold qfPoly; norm_num) (Or.inl (by simp)) _ _ .P3 ⟨1, by decide, by decide, by decide, by decide⟩
    · have hp : ratPtQ7 4 = Stage2.mkPt (((1 : ℤ) : ℤ_[7]) : ℚ_[7]) (((1 : ℤ) : ℤ_[7]) : ℚ_[7]) (((1 : ℤ) : ℤ_[7]) : ℚ_[7])
          (by norm_num) (by unfold qfPoly; norm_num) := by
        rw [ratPtQ7, Stage2.P4_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩
      change redPt7 (ratPtQ7 4) = diskPt7 .P4
      rw [hp]; exact hred_int 1 1 1 (by unfold qfPoly; norm_num) (Or.inl (by simp)) _ _ .P4 ⟨1, by decide, by decide, by decide, by decide⟩
  rw [hred_p] at hred
  have hd : diskB3B s = ratPtDisk p := diskPt7_injective hred
  have hne : diskB3B s ≠ ratPtDisk p := by fin_cases p <;> fin_cases s <;> decide
  exact hne hd

private theorem ratPtQ7_eq_mkPt (p : Fin 5) :
    ∃ (hne : ((ratPtCoords p).1 : ℚ_[7]) ≠ 0 ∨ ((ratPtCoords p).2.1 : ℚ_[7]) ≠ 0 ∨ ((ratPtCoords p).2.2 : ℚ_[7]) ≠ 0)
      (hQ : qfPoly ((ratPtCoords p).1 : ℚ_[7]) ((ratPtCoords p).2.1 : ℚ_[7]) ((ratPtCoords p).2.2 : ℚ_[7]) = 0),
      ratPtQ7 p = Stage2.mkPt _ _ _ hne hQ := by
  fin_cases p
  all_goals
    dsimp only [ratPtCoords]
    refine ⟨by norm_num, by unfold qfPoly; norm_num, ?_⟩
    simp only [ratPtQ7, Stage2.P0_pt, Stage2.P1_pt, Stage2.P2_pt, Stage2.P3_pt, Stage2.P4_pt, Stage2.mkPt_eq_iff]
    exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩

private theorem unit_mod7_u0_cube_pt (p : Fin 5) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 6 u0_cube_list5 (ratPtCoords p).1 (ratPtCoords p).2.1 (ratPtCoords p).2.2) ≠ 0 := by
  fin_cases p <;> decide +kernel

private theorem unit_mod7_uqB_pt (p : Fin 5) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 4 uqB_list5 (ratPtCoords p).1 (ratPtCoords p).2.1 (ratPtCoords p).2.2) ≠ 0 := by
  fin_cases p <;> decide +kernel

private theorem unit_mod7_L1_pt (p : Fin 5) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 1 L1_list5 (ratPtCoords p).1 (ratPtCoords p).2.1 (ratPtCoords p).2.2) ≠ 0 := by
  fin_cases p <;> decide +kernel

private theorem unit_mod7_L0_pt_ne0 {p : Fin 5} (hp : p ≠ 0) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 1 L0_list5 (ratPtCoords p).1 (ratPtCoords p).2.1 (ratPtCoords p).2.2) ≠ 0 := by
  fin_cases p
  · exact absurd rfl hp
  all_goals decide +kernel

private theorem toZModPow5_log7_uChainB_at_ratPt (iE : Fin 3) (p : Fin 5)
    (hfu : ∀ k : Fin 14, ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 6 (chainFSteps5 iE k) (ratPtCoords p).1 (ratPtCoords p).2.1 (ratPtCoords p).2.2) ≠ 0)
    (hWBu : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 4 (chainFWB5 iE) (ratPtCoords p).1 (ratPtCoords p).2.1 (ratPtCoords p).2.2) ≠ 0) :
    Stage2.ordAt (Stage2.ptPlace (ratPtQ7 p)) (basisUChainB iE) = 0 ∧
    PadicInt.toZModPow 5 (log7 (Stage2.evalDiv (basisUChainB iE) (Finsupp.single (Stage2.ptPlace (ratPtQ7 p)) 1))) =
      chainBLogPt5 (chainFSteps5 iE) (chainFWB5 iE) (ratPtCoords p).1 (ratPtCoords p).2.1 (ratPtCoords p).2.2 := by
  obtain ⟨hne, hQ, hp_eq⟩ := ratPtQ7_eq_mkPt p
  have hQ' : qfPoly (((ratPtCoords p).1 : ℤ_[7]) : ℚ_[7]) (((ratPtCoords p).2.1 : ℤ_[7]) : ℚ_[7])
      (((ratPtCoords p).2.2 : ℤ_[7]) : ℚ_[7]) = 0 := by simpa using hQ
  have hne' : (((ratPtCoords p).1 : ℤ_[7]) : ℚ_[7]) ≠ 0 ∨ (((ratPtCoords p).2.1 : ℤ_[7]) : ℚ_[7]) ≠ 0 ∨
      (((ratPtCoords p).2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := by simpa using hne
  have hp_eq' : ratPtQ7 p = Stage2.mkPt _ _ _ hne' hQ' := by
    rw [hp_eq, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  rw [hp_eq']
  fin_cases iE
  · exact toZModPow5_log7_evalDiv_uChainB_pt chainResultD1 hQ' hne' hfu (unit_mod7_u0_cube_pt p) hWBu (unit_mod7_uqB_pt p)
  · exact toZModPow5_log7_evalDiv_uChainB_pt chainResultD2 hQ' hne' hfu (unit_mod7_u0_cube_pt p) hWBu (unit_mod7_uqB_pt p)
  · exact toZModPow5_log7_evalDiv_uChainB_pt chainResultD4 hQ' hne' hfu (unit_mod7_u0_cube_pt p) hWBu (unit_mod7_uqB_pt p)

private theorem toZModPow5_log7_uL10_at_ratPt {p : Fin 5} (hp : p ≠ 0) :
    Stage2.ordAt (Stage2.ptPlace (ratPtQ7 p)) uL10Q7 = 0 ∧
    PadicInt.toZModPow 5 (log7 (Stage2.evalDiv uL10Q7 (Finsupp.single (Stage2.ptPlace (ratPtQ7 p)) 1))) =
      log7RatioPt5 1 L1_list5 L0_list5 (ratPtCoords p).1 (ratPtCoords p).2.1 (ratPtCoords p).2.2 := by
  have hL1_ne : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L1_V1 ℤ_[7]) ≠ 0 := by rw [L1_Q7_eq]; exact L1_V1_Q7_ne_zero
  have hL0_ne : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L0_V1 ℤ_[7]) ≠ 0 := by rw [L0_Q7_eq]; exact L0_V1_Q7_ne_zero
  have hu_eq : uL10Q7 =
      Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L1_V1 ℤ_[7])) hL1_ne /
      Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L0_V1 ℤ_[7])) hL0_ne := by
    unfold uL10Q7
    exact congrArg₂ (· / ·) (toFuncFieldUnit_congr L1_Q7_eq.symm _ hL1_ne)
      (toFuncFieldUnit_congr L0_Q7_eq.symm _ hL0_ne)
  obtain ⟨hne, hQ, hp_eq⟩ := ratPtQ7_eq_mkPt p
  have hQ' : qfPoly (((ratPtCoords p).1 : ℤ_[7]) : ℚ_[7]) (((ratPtCoords p).2.1 : ℤ_[7]) : ℚ_[7])
      (((ratPtCoords p).2.2 : ℤ_[7]) : ℚ_[7]) = 0 := by simpa using hQ
  have hne' : (((ratPtCoords p).1 : ℤ_[7]) : ℚ_[7]) ≠ 0 ∨ (((ratPtCoords p).2.1 : ℤ_[7]) : ℚ_[7]) ≠ 0 ∨
      (((ratPtCoords p).2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := by simpa using hne
  have hp_eq' : ratPtQ7 p = Stage2.mkPt _ _ _ hne' hQ' := by
    rw [hp_eq, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  rw [hp_eq', hu_eq]
  exact toZModPow5_log7_evalDiv_ratio_pt L1_mod5 L0_mod5 hL1_ne hL0_ne hQ' hne'
    (unit_mod7_L1_pt p) (unit_mod7_L0_pt_ne0 hp)

/-- Coordinates of `P_p - P_0` in `(D₁, D₂, D₄, div(g_rel))`. -/
def ratPtBasisCoords (p : Fin 5) : Fin 4 → ℤ :=
  match p with
  | 0 => ![0, 0, 0, 0]
  | 1 => ![1, 0, 0, 0]
  | 2 => ![0, 1, 0, 0]
  | 3 => ![-2, -1, 3, 1]
  | 4 => ![0, 0, 1, 0]

private theorem ratPt_diff_Q7_eq_linear (p : Fin 5) :
    Finsupp.single (Stage2.ptPlace (ratPtQ7 p)) (1 : ℤ) - Finsupp.single (Stage2.Place.inf .P0) 1 =
      (ratPtBasisCoords p 0) • basisDivQ7 0 + (ratPtBasisCoords p 1) • basisDivQ7 1 +
      (ratPtBasisCoords p 2) • basisDivQ7 2 + (ratPtBasisCoords p 3) • Stage2.divFuncRaw gRelUnitQ7 := by
  fin_cases p
  · simp [ratPtQ7, Stage2.ptPlace_P0, ratPtBasisCoords]
  · simp [ratPtQ7, basisDivQ7, ratPtBasisCoords]
  · simp [ratPtQ7, basisDivQ7, ratPtBasisCoords]
  · simp only [ratPtQ7, basisDivQ7, ratPtBasisCoords, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_zsmul]
    rw [D3_relation_Q7]; abel
  · simp [ratPtQ7, basisDivQ7, ratPtBasisCoords]

/-- Master computable mod-`7^5` formula for `-h7Loc (P_a - P_b) (P_c - P_d)` when `c, d ≠ P3`. -/
def negH7LocMod5 (a b c d : Fin 5) : ZMod (7 ^ 5) :=
  let cD : Fin 4 → ℤ := fun i => ratPtBasisCoords a i - ratPtBasisCoords b i
  let cE : Fin 3 → ℤ := fun j => ratPtBasisCoords c j.castSucc - ratPtBasisCoords d j.castSucc
  let intTot : ZMod (7 ^ 5) :=
    ∑ iD : Fin 3, ∑ iE : Fin 3, (cD iD.castSucc : ZMod (7 ^ 5)) * (cE iE : ZMod (7 ^ 5)) * pairTinyMod5 iD iE
  let lfD : ZMod (7 ^ 5) :=
    ∑ iE : Fin 3, (cE iE : ZMod (7 ^ 5)) *
      ((659 * (cD 0 + cD 1 + cD 2) : ZMod (7 ^ 5)) * logL10OnB5 iE +
       (∑ iD : Fin 3, (cD iD.castSucc : ZMod (7 ^ 5)) * logChainAOnB5 iD iE) +
       (659 * cD 3 : ZMod (7 ^ 5)) * logGrelOnB5 iE)
  let pa := ratPtCoords a
  let pb := ratPtCoords b
  let l10E : ZMod (7 ^ 5) :=
    if cE 0 + cE 1 + cE 2 = 0 then 0 else
      (659 * (cE 0 + cE 1 + cE 2) : ZMod (7 ^ 5)) *
        (log7RatioPt5 1 L1_list5 L0_list5 pa.1 pa.2.1 pa.2.2 - log7RatioPt5 1 L1_list5 L0_list5 pb.1 pb.2.1 pb.2.2)
  let lgE : ZMod (7 ^ 5) :=
    l10E + ∑ iE : Fin 3, if cE iE = 0 then 0 else
      (cE iE : ZMod (7 ^ 5)) *
        (chainBLogPt5 (chainFSteps5 iE) (chainFWB5 iE) pa.1 pa.2.1 pa.2.2 -
         chainBLogPt5 (chainFSteps5 iE) (chainFWB5 iE) pb.1 pb.2.1 pb.2.2);
  -((10074 : ZMod (7 ^ 5)) ^ 2 * (intTot + lfD + 659 * lgE))

private theorem divFuncRaw_pow_local (u : (Stage2.QfFuncField ℚ_[7])ˣ) (n : ℕ) :
    Stage2.divFuncRaw (u ^ n) = n • Stage2.divFuncRaw u := by
  ext v; simp [Stage2.divFuncRaw_apply, Stage2.ordAt_pow]

private theorem divFuncRaw_zpow_local (u : (Stage2.QfFuncField ℚ_[7])ˣ) (z : ℤ) :
    Stage2.divFuncRaw (u ^ z) = z • Stage2.divFuncRaw u := by
  ext v; simp [Stage2.divFuncRaw_apply, Stage2.ordAt_zpow]

/-- **Master Mod-`7^5` Local Height Theorem**: computes `PadicInt.toZModPow 5 (-h7Loc (P_a - P_b) (P_c - P_d))`
for any disjoint pair `(P_a - P_b, P_c - P_d)` of rational points with `c, d ≠ P₃`. -/
theorem toZModPow5_neg_h7Loc_ratPts {a b c d : Fin 5}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hc3 : c ≠ 3) (hd3 : d ≠ 3)
    (hact : ∀ iE : Fin 3, ratPtBasisCoords c iE.castSucc - ratPtBasisCoords d iE.castSucc ≠ 0 →
      (∀ k : Fin 14, ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
        (evalListPt5 6 (chainFSteps5 iE k) (ratPtCoords a).1 (ratPtCoords a).2.1 (ratPtCoords a).2.2) ≠ 0) ∧
      (ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
        (evalListPt5 4 (chainFWB5 iE) (ratPtCoords a).1 (ratPtCoords a).2.1 (ratPtCoords a).2.2) ≠ 0) ∧
      (∀ k : Fin 14, ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
        (evalListPt5 6 (chainFSteps5 iE k) (ratPtCoords b).1 (ratPtCoords b).2.1 (ratPtCoords b).2.2) ≠ 0) ∧
      (ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
        (evalListPt5 4 (chainFWB5 iE) (ratPtCoords b).1 (ratPtCoords b).2.1 (ratPtCoords b).2.2) ≠ 0)) :
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (ratPtQ a) (ratPtQ b)) (divDiffPt (ratPtQ c) (ratPtQ d))) =
      negH7LocMod5 a b c d := by
  let cD : Fin 4 → ℤ := fun i => ratPtBasisCoords a i - ratPtBasisCoords b i
  let cE : Fin 3 → ℤ := fun j => ratPtBasisCoords c j.castSucc - ratPtBasisCoords d j.castSucc
  have hcE3 : ratPtBasisCoords c 3 - ratPtBasisCoords d 3 = 0 := by
    have h1 : ratPtBasisCoords c 3 = 0 := by fin_cases c <;> first | rfl | exact absurd rfl hc3
    have h2 : ratPtBasisCoords d 3 = 0 := by fin_cases d <;> first | rfl | exact absurd rfl hd3
    omega
  let DQ : Stage2.Div0 ℚ := divDiffPt (ratPtQ a) (ratPtQ b)
  let EQ : Stage2.Div0 ℚ := divDiffPt (ratPtQ c) (ratPtQ d)
  let D7 : Stage2.Div0 ℚ_[7] := mapDiv0Q7 DQ
  let E7 : Stage2.Div0 ℚ_[7] := mapDiv0Q7 EQ
  have hφ : ratToQ7 = algebraMap ℚ ℚ_[7] := RingHom.ext fun q => by simp [ratToQ7]
  have hD7_val : D7.1 = Finsupp.single (Stage2.ptPlace (ratPtQ7 a)) 1 - Finsupp.single (Stage2.ptPlace (ratPtQ7 b)) 1 := by
    simp [D7, DQ, mapDiv0Q7, mapDivQ7, hφ, divDiffPt, map_sub, Stage2.mapDiv_ptPlace, mapPt_ratPt]
  have hE7_val : E7.1 = Finsupp.single (Stage2.ptPlace (ratPtQ7 c)) 1 - Finsupp.single (Stage2.ptPlace (ratPtQ7 d)) 1 := by
    simp [E7, EQ, mapDiv0Q7, mapDivQ7, hφ, divDiffPt, map_sub, Stage2.mapDiv_ptPlace, mapPt_ratPt]
  have hD7_lin : D7.1 = cD 0 • basisDivQ7 0 + cD 1 • basisDivQ7 1 + cD 2 • basisDivQ7 2 +
      cD 3 • Stage2.divFuncRaw gRelUnitQ7 := by
    have ha := ratPt_diff_Q7_eq_linear a
    have hb := ratPt_diff_Q7_eq_linear b
    have hsub : D7.1 = (Finsupp.single (Stage2.ptPlace (ratPtQ7 a)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) -
        (Finsupp.single (Stage2.ptPlace (ratPtQ7 b)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) := by
      rw [hD7_val]; abel
    rw [hsub, ha, hb]
    simp only [cD, sub_zsmul]; abel
  have hE7_lin : E7.1 = cE 0 • basisDivQ7 0 + cE 1 • basisDivQ7 1 + cE 2 • basisDivQ7 2 := by
    have hc := ratPt_diff_Q7_eq_linear c
    have hd := ratPt_diff_Q7_eq_linear d
    have hsub : E7.1 = (Finsupp.single (Stage2.ptPlace (ratPtQ7 c)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) -
        (Finsupp.single (Stage2.ptPlace (ratPtQ7 d)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) := by
      rw [hE7_val]; abel
    rw [hsub, hc, hd]
    have h3 : (ratPtBasisCoords c 3 - ratPtBasisCoords d 3) • Stage2.divFuncRaw gRelUnitQ7 = 0 := by
      rw [hcE3, zero_zsmul]
    calc _ = (ratPtBasisCoords c 0 - ratPtBasisCoords d 0) • basisDivQ7 0 +
            (ratPtBasisCoords c 1 - ratPtBasisCoords d 1) • basisDivQ7 1 +
            (ratPtBasisCoords c 2 - ratPtBasisCoords d 2) • basisDivQ7 2 +
            (ratPtBasisCoords c 3 - ratPtBasisCoords d 3) • Stage2.divFuncRaw gRelUnitQ7 := by
          simp only [sub_zsmul]; abel
      _ = _ := by rw [h3, add_zero]; rfl
  -- Build combined tiny lists `L_D` (in `B3_A`) and `L_E` (in `B3_B`) and units `f_D, g_E`!
  let L_D := tinyScale (cD 0) (basisTinyA 0) ++ tinyScale (cD 1) (basisTinyA 1) ++ tinyScale (cD 2) (basisTinyA 2)
  let L_E := tinyScale (cE 0) (basisTinyB 0) ++ tinyScale (cE 1) (basisTinyB 1) ++ tinyScale (cE 2) (basisTinyB 2)
  let f_D : (Stage2.QfFuncField ℚ_[7])ˣ :=
    uL10Q7 ^ (659 * (cD 0 + cD 1 + cD 2)) *
    (basisUChainA 0 ^ cD 0 * basisUChainA 1 ^ cD 1 * basisUChainA 2 ^ cD 2) *
    gRelUnitQ7 ^ (659 * cD 3)
  let g_E : (Stage2.QfFuncField ℚ_[7])ˣ :=
    uL10Q7 ^ (659 * (cE 0 + cE 1 + cE 2)) *
    (basisUChainB 0 ^ cE 0 * basisUChainB 1 ^ cE 1 * basisUChainB 2 ^ cE 2)
  have hf_D : 659 • D7.1 = tinyDiv L_D + Stage2.divFuncRaw f_D := by
    have hns : ∀ (k : ℤ) (X : Stage2.Div ℚ_[7]), (659 : ℕ) • (k • X) = k • ((659 : ℕ) • X) := fun k X => by
      rw [← natCast_zsmul, ← natCast_zsmul, smul_comm]
    rw [hD7_lin, smul_add, smul_add, smul_add, hns, hns, hns,
      basis_decompA 0, basis_decompA 1, basis_decompA 2]
    have h659g : (659 : ℕ) • (cD 3 • Stage2.divFuncRaw gRelUnitQ7) = Stage2.divFuncRaw (gRelUnitQ7 ^ (659 * cD 3)) := by
      rw [← natCast_zsmul, smul_smul, divFuncRaw_zpow_local]; rfl
    rw [h659g]
    simp only [L_D, tinyDiv_append, tinyDiv_tinyScale, f_D, Stage2.divFuncRaw_mul, divFuncRaw_zpow_local,
      divFuncRaw_pow_local]
    ext v; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have hg_E : 659 • E7.1 = tinyDiv L_E + Stage2.divFuncRaw g_E := by
    have hns : ∀ (k : ℤ) (X : Stage2.Div ℚ_[7]), (659 : ℕ) • (k • X) = k • ((659 : ℕ) • X) := fun k X => by
      rw [← natCast_zsmul, ← natCast_zsmul, smul_comm]
    rw [hE7_lin, smul_add, smul_add, hns, hns, hns,
      basis_decompB 0, basis_decompB 1, basis_decompB 2]
    simp only [L_E, tinyDiv_append, tinyDiv_tinyScale, g_E, Stage2.divFuncRaw_mul, divFuncRaw_zpow_local,
      divFuncRaw_pow_local]
    ext v; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have hLD_disks : ∀ t ∈ L_D, t.1 = .P1 ∨ t.1 = .P2 ∨ t.1 = .P3 := by
    intro t ht; simp only [L_D, List.mem_append] at ht
    rcases ht with (h | h) | h
    · obtain ⟨s, hs, hst⟩ := mem_tinyScale_disk h; rw [← hst]; exact basisTinyA_disks 0 hs
    · obtain ⟨s, hs, hst⟩ := mem_tinyScale_disk h; rw [← hst]; exact basisTinyA_disks 1 hs
    · obtain ⟨s, hs, hst⟩ := mem_tinyScale_disk h; rw [← hst]; exact basisTinyA_disks 2 hs
  have hLE_disks : ∀ t ∈ L_E, t.1 = .V0 ∨ t.1 = .V1 ∨ t.1 = .V2 := by
    intro t ht; simp only [L_E, List.mem_append] at ht
    rcases ht with (h | h) | h
    · obtain ⟨s, hs, hst⟩ := mem_tinyScale_disk h; rw [← hst]; exact basisTinyB_disks 0 hs
    · obtain ⟨s, hs, hst⟩ := mem_tinyScale_disk h; rw [← hst]; exact basisTinyB_disks 1 hs
    · obtain ⟨s, hs, hst⟩ := mem_tinyScale_disk h; rw [← hst]; exact basisTinyB_disks 2 hs
  have hdisj_AB : ∀ t₁ ∈ L_D, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1 := fun t₁ h1 t₂ h2 => by
    rcases hLD_disks t₁ h1 with h1' | h1' | h1' <;> rcases hLE_disks t₂ h2 with h2' | h2' | h2' <;>
      rw [h1', h2'] <;> decide
  have hE_in_B : ∀ t₂ ∈ L_E, t₂.1 ∈ quadB.toFinset := fun t₂ h2 => by
    rcases hLE_disks t₂ h2 with h | h | h <;> rw [h] <;> decide
  have hDE_Q : Disjoint DQ.1.support EQ.1.support := by
    rw [Finset.disjoint_left]
    intro v hvD hvE
    have h1 := Finsupp.support_sub hvD
    have h2 := Finsupp.support_sub hvE
    rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2c | h2d
    · exact ratPtQ_ne hac ((Finset.mem_singleton.mp (Finsupp.support_single_subset h1a)).symm.trans
        (Finset.mem_singleton.mp (Finsupp.support_single_subset h2c)))
    · exact ratPtQ_ne had ((Finset.mem_singleton.mp (Finsupp.support_single_subset h1a)).symm.trans
        (Finset.mem_singleton.mp (Finsupp.support_single_subset h2d)))
    · exact ratPtQ_ne hbc ((Finset.mem_singleton.mp (Finsupp.support_single_subset h1b)).symm.trans
        (Finset.mem_singleton.mp (Finsupp.support_single_subset h2c)))
    · exact ratPtQ_ne hbd ((Finset.mem_singleton.mp (Finsupp.support_single_subset h1b)).symm.trans
        (Finset.mem_singleton.mp (Finsupp.support_single_subset h2d)))
  have hDE : Disjoint D7.1.support E7.1.support := disjoint_mapDiv (algebraMap ℚ ℚ_[7]) hDE_Q
  have hLE_D : Disjoint (tinyDiv L_E).support D7.1.support := by
    rw [Finset.disjoint_left]
    intro v hvE hvD
    have hmem_L : ∃ t ∈ L_E, v = Stage2.ptPlace (diskParamPt t.1 t.2.1) ∨ v = Stage2.ptPlace (diskParamPt t.1 t.2.2) := by
      have hsub : ∀ (L : List (Disk11 × ℤ_[7] × ℤ_[7])), v ∈ (tinyDiv L).support →
          ∃ t ∈ L, v = Stage2.ptPlace (diskParamPt t.1 t.2.1) ∨ v = Stage2.ptPlace (diskParamPt t.1 t.2.2) := by
        intro L; induction L with
        | nil => simp [tinyDiv]
        | cons t rest ih =>
          intro hv; rw [tinyDiv_cons] at hv
          rcases Finset.mem_union.mp (Finsupp.support_add hv) with h1 | h2
          · rcases Finset.mem_union.mp (Finsupp.support_sub h1) with h1a | h1b
            · exact ⟨t, List.mem_cons_self, Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h1a))⟩
            · exact ⟨t, List.mem_cons_self, Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h1b))⟩
          · obtain ⟨s, hs, hvs⟩ := ih h2; exact ⟨s, List.mem_cons_of_mem _ hs, hvs⟩
      exact hsub L_E hvE
    obtain ⟨t, ht, hvt⟩ := hmem_L
    rw [hD7_val] at hvD
    have hv_ab : v = Stage2.ptPlace (ratPtQ7 a) ∨ v = Stage2.ptPlace (ratPtQ7 b) := by
      rcases Finset.mem_union.mp (Finsupp.support_sub hvD) with ha' | hb'
      · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset ha'))
      · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hb'))
    rcases hLE_disks t ht with hV | hV | hV
    · rcases hvt with rfl | rfl <;> rcases hv_ab with h | h
      · rw [hV] at h; exact ratPtQ7_ne_diskB3B a 0 _ h
      · rw [hV] at h; exact ratPtQ7_ne_diskB3B b 0 _ h
      · rw [hV] at h; exact ratPtQ7_ne_diskB3B a 0 _ h
      · rw [hV] at h; exact ratPtQ7_ne_diskB3B b 0 _ h
    · rcases hvt with rfl | rfl <;> rcases hv_ab with h | h
      · rw [hV] at h; exact ratPtQ7_ne_diskB3B a 1 _ h
      · rw [hV] at h; exact ratPtQ7_ne_diskB3B b 1 _ h
      · rw [hV] at h; exact ratPtQ7_ne_diskB3B a 1 _ h
      · rw [hV] at h; exact ratPtQ7_ne_diskB3B b 1 _ h
    · rcases hvt with rfl | rfl <;> rcases hv_ab with h | h
      · rw [hV] at h; exact ratPtQ7_ne_diskB3B a 2 _ h
      · rw [hV] at h; exact ratPtQ7_ne_diskB3B b 2 _ h
      · rw [hV] at h; exact ratPtQ7_ne_diskB3B a 2 _ h
      · rw [hV] at h; exact ratPtQ7_ne_diskB3B b 2 _ h
  -- Apply `h7LocQ7_eq_h7Raw_of_in_quadB`!
  change PadicInt.toZModPow 5 (-h7LocQ7 D7 E7) = _
  rw [h7LocQ7_eq_h7Raw_of_in_quadB hDE hdisj_AB hE_in_B hLE_D hf_D hg_E]
  unfold h7Raw
  rw [map_neg, map_mul, map_pow, toZModPow5_inv659Z7, map_add, map_add, map_mul, map_ofNat]
  -- Term 1: `pairTinyList L_D L_E`
  have hT1 : PadicInt.toZModPow 5 (pairTinyList L_D L_E hdisj_AB) =
      ∑ iD : Fin 3, ∑ iE : Fin 3, (cD iD.castSucc : ZMod (7 ^ 5)) * (cE iE : ZMod (7 ^ 5)) * pairTinyMod5 iD iE := by
    have hsplit : ∀ (X : List (Disk11 × ℤ_[7] × ℤ_[7])) (hX : ∀ t₁ ∈ X, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1)
        (hX0 : ∀ t₁ ∈ X, ∀ t₂ ∈ basisTinyB 0, t₂.1 ≠ t₁.1)
        (hX1 : ∀ t₁ ∈ X, ∀ t₂ ∈ basisTinyB 1, t₂.1 ≠ t₁.1)
        (hX2 : ∀ t₁ ∈ X, ∀ t₂ ∈ basisTinyB 2, t₂.1 ≠ t₁.1),
        pairTinyList X L_E hX =
          (cE 0 : ℤ_[7]) * pairTinyList X (basisTinyB 0) hX0 +
          (cE 1 : ℤ_[7]) * pairTinyList X (basisTinyB 1) hX1 +
          (cE 2 : ℤ_[7]) * pairTinyList X (basisTinyB 2) hX2 := by
      intro X hX hX0 hX1 hX2
      have h01 : ∀ t₁ ∈ X, ∀ t₂ ∈ tinyScale (cE 0) (basisTinyB 0) ++ tinyScale (cE 1) (basisTinyB 1), t₂.1 ≠ t₁.1 :=
        fun t₁ h1 t₂ h2 => hX t₁ h1 t₂ (List.mem_append_left _ h2)
      have h0s : ∀ t₁ ∈ X, ∀ t₂ ∈ tinyScale (cE 0) (basisTinyB 0), t₂.1 ≠ t₁.1 :=
        fun t₁ h1 t₂ h2 => h01 t₁ h1 t₂ (List.mem_append_left _ h2)
      have h1s : ∀ t₁ ∈ X, ∀ t₂ ∈ tinyScale (cE 1) (basisTinyB 1), t₂.1 ≠ t₁.1 :=
        fun t₁ h1 t₂ h2 => h01 t₁ h1 t₂ (List.mem_append_right _ h2)
      have h2s : ∀ t₁ ∈ X, ∀ t₂ ∈ tinyScale (cE 2) (basisTinyB 2), t₂.1 ≠ t₁.1 :=
        fun t₁ h1 t₂ h2 => hX t₁ h1 t₂ (List.mem_append_right _ h2)
      rw [show pairTinyList X L_E hX =
            pairTinyList X (tinyScale (cE 0) (basisTinyB 0) ++ tinyScale (cE 1) (basisTinyB 1)) h01 +
            pairTinyList X (tinyScale (cE 2) (basisTinyB 2)) h2s from pairTinyList_append_right _ _ _ hX,
          pairTinyList_append_right _ _ _ h01,
          pairTinyList_tinyScale_right (cE 0) X (basisTinyB 0) hX0 h0s,
          pairTinyList_tinyScale_right (cE 1) X (basisTinyB 1) hX1 h1s,
          pairTinyList_tinyScale_right (cE 2) X (basisTinyB 2) hX2 h2s]
    have hD01 : ∀ t₁ ∈ tinyScale (cD 0) (basisTinyA 0) ++ tinyScale (cD 1) (basisTinyA 1), ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1 :=
      fun t₁ h1 t₂ h2 => hdisj_AB t₁ (List.mem_append_left _ h1) t₂ h2
    have hD0 : ∀ t₁ ∈ tinyScale (cD 0) (basisTinyA 0), ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1 :=
      fun t₁ h1 t₂ h2 => hD01 t₁ (List.mem_append_left _ h1) t₂ h2
    have hD1 : ∀ t₁ ∈ tinyScale (cD 1) (basisTinyA 1), ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1 :=
      fun t₁ h1 t₂ h2 => hD01 t₁ (List.mem_append_right _ h1) t₂ h2
    have hD2 : ∀ t₁ ∈ tinyScale (cD 2) (basisTinyA 2), ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1 :=
      fun t₁ h1 t₂ h2 => hdisj_AB t₁ (List.mem_append_right _ h1) t₂ h2
    have hA_LE : ∀ iD : Fin 3, ∀ t₁ ∈ basisTinyA iD, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1 := fun iD t₁ h1 t₂ h2 => by
      rcases basisTinyA_disks iD h1 with h1' | h1' | h1' <;> rcases hLE_disks t₂ h2 with h2' | h2' | h2' <;>
        rw [h1', h2'] <;> decide
    rw [show pairTinyList L_D L_E hdisj_AB =
          pairTinyList (tinyScale (cD 0) (basisTinyA 0) ++ tinyScale (cD 1) (basisTinyA 1)) L_E hD01 +
          pairTinyList (tinyScale (cD 2) (basisTinyA 2)) L_E hD2 from pairTinyList_append_left _ _ _ hdisj_AB,
        pairTinyList_append_left _ _ _ hD01,
        pairTinyList_tinyScale_left (cD 0) (basisTinyA 0) L_E (hA_LE 0) hD0,
        pairTinyList_tinyScale_left (cD 1) (basisTinyA 1) L_E (hA_LE 1) hD1,
        pairTinyList_tinyScale_left (cD 2) (basisTinyA 2) L_E (hA_LE 2) hD2,
        hsplit (basisTinyA 0) (hA_LE 0) (basisTinyA_disj_B 0 0) (basisTinyA_disj_B 0 1) (basisTinyA_disj_B 0 2),
        hsplit (basisTinyA 1) (hA_LE 1) (basisTinyA_disj_B 1 0) (basisTinyA_disj_B 1 1) (basisTinyA_disj_B 1 2),
        hsplit (basisTinyA 2) (hA_LE 2) (basisTinyA_disj_B 2 0) (basisTinyA_disj_B 2 1) (basisTinyA_disj_B 2 2)]
    simp only [map_add, map_mul, map_intCast, toZModPow5_pairTiny_basis, Fin.sum_univ_three]
    have hcs0 : (0 : Fin 3).castSucc = 0 := rfl
    have hcs1 : (1 : Fin 3).castSucc = 1 := rfl
    have hcs2 : (2 : Fin 3).castSucc = 2 := rfl
    rw [hcs0, hcs1, hcs2]
    ring
  -- Term 2: `log7 (evalDiv f_D (tinyDiv L_E))`
  have hT2 : PadicInt.toZModPow 5 (log7 (Stage2.evalDiv f_D (tinyDiv L_E))) =
      ∑ iE : Fin 3, (cE iE : ZMod (7 ^ 5)) *
        ((659 * (cD 0 + cD 1 + cD 2) : ZMod (7 ^ 5)) * logL10OnB5 iE +
         (∑ iD : Fin 3, (cD iD.castSucc : ZMod (7 ^ 5)) * logChainAOnB5 iD iE) +
         (659 * cD 3 : ZMod (7 ^ 5)) * logGrelOnB5 iE) := by
    have hf_on_B : ∀ iE : Fin 3,
        (∀ v ∈ (tinyDiv (basisTinyB iE)).support, Stage2.ordAt v f_D = 0) ∧
        PadicInt.toZModPow 5 (log7 (Stage2.evalDiv f_D (tinyDiv (basisTinyB iE)))) =
          (659 * (cD 0 + cD 1 + cD 2) : ZMod (7 ^ 5)) * logL10OnB5 iE +
          (∑ iD : Fin 3, (cD iD.castSucc : ZMod (7 ^ 5)) * logChainAOnB5 iD iE) +
          (659 * cD 3 : ZMod (7 ^ 5)) * logGrelOnB5 iE := by
      intro iE
      have hL10 := toZModPow5_log7_uL10_on_basisB iE
      have hA0 := toZModPow5_log7_uChainA_on_basisB 0 iE
      have hA1 := toZModPow5_log7_uChainA_on_basisB 1 iE
      have hA2 := toZModPow5_log7_uChainA_on_basisB 2 iE
      have hgR := toZModPow5_log7_gRel_on_basisB iE
      have ho_L10 : ∀ v ∈ (tinyDiv (basisTinyB iE)).support, Stage2.ordAt v (uL10Q7 ^ (659 * (cD 0 + cD 1 + cD 2))) = 0 :=
        fun v hv => by rw [Stage2.ordAt_zpow, hL10.1 v hv, mul_zero]
      have ho_A0 : ∀ v ∈ (tinyDiv (basisTinyB iE)).support, Stage2.ordAt v (basisUChainA 0 ^ cD 0) = 0 :=
        fun v hv => by rw [Stage2.ordAt_zpow, hA0.1 v hv, mul_zero]
      have ho_A1 : ∀ v ∈ (tinyDiv (basisTinyB iE)).support, Stage2.ordAt v (basisUChainA 1 ^ cD 1) = 0 :=
        fun v hv => by rw [Stage2.ordAt_zpow, hA1.1 v hv, mul_zero]
      have ho_A2 : ∀ v ∈ (tinyDiv (basisTinyB iE)).support, Stage2.ordAt v (basisUChainA 2 ^ cD 2) = 0 :=
        fun v hv => by rw [Stage2.ordAt_zpow, hA2.1 v hv, mul_zero]
      have ho_A01 : ∀ v ∈ (tinyDiv (basisTinyB iE)).support, Stage2.ordAt v (basisUChainA 0 ^ cD 0 * basisUChainA 1 ^ cD 1) = 0 :=
        fun v hv => by rw [Stage2.ordAt_mul, ho_A0 v hv, ho_A1 v hv, add_zero]
      have ho_A : ∀ v ∈ (tinyDiv (basisTinyB iE)).support,
          Stage2.ordAt v (basisUChainA 0 ^ cD 0 * basisUChainA 1 ^ cD 1 * basisUChainA 2 ^ cD 2) = 0 :=
        fun v hv => by rw [Stage2.ordAt_mul, ho_A01 v hv, ho_A2 v hv, add_zero]
      have ho_LA : ∀ v ∈ (tinyDiv (basisTinyB iE)).support,
          Stage2.ordAt v (uL10Q7 ^ (659 * (cD 0 + cD 1 + cD 2)) *
            (basisUChainA 0 ^ cD 0 * basisUChainA 1 ^ cD 1 * basisUChainA 2 ^ cD 2)) = 0 :=
        fun v hv => by rw [Stage2.ordAt_mul, ho_L10 v hv, ho_A v hv, add_zero]
      have ho_g : ∀ v ∈ (tinyDiv (basisTinyB iE)).support, Stage2.ordAt v (gRelUnitQ7 ^ (659 * cD 3)) = 0 :=
        fun v hv => by rw [Stage2.ordAt_zpow, hgR.1 v hv, mul_zero]
      refine ⟨fun v hv => by rw [show f_D = _ from rfl, Stage2.ordAt_mul, ho_LA v hv, ho_g v hv, add_zero], ?_⟩
      change PadicInt.toZModPow 5 (log7 (Stage2.evalDiv
        (uL10Q7 ^ (659 * (cD 0 + cD 1 + cD 2)) *
          (basisUChainA 0 ^ cD 0 * basisUChainA 1 ^ cD 1 * basisUChainA 2 ^ cD 2) *
          gRelUnitQ7 ^ (659 * cD 3)) (tinyDiv (basisTinyB iE)))) = _
      rw [log7_evalDiv_mul ho_LA ho_g, log7_evalDiv_mul ho_L10 ho_A, log7_evalDiv_mul ho_A01 ho_A2,
        log7_evalDiv_mul ho_A0 ho_A1,
        log7_evalDiv_zpow hL10.1, log7_evalDiv_zpow hA0.1, log7_evalDiv_zpow hA1.1,
        log7_evalDiv_zpow hA2.1, log7_evalDiv_zpow hgR.1]
      simp only [map_add, map_mul, map_intCast, hL10.2, hA0.2, hA1.2, hA2.2, hgR.2, Fin.sum_univ_three]
      push_cast; ring
    have hLE_div : tinyDiv L_E = (cE 0 • tinyDiv (basisTinyB 0) + cE 1 • tinyDiv (basisTinyB 1)) +
        cE 2 • tinyDiv (basisTinyB 2) := by
      simp only [L_E, tinyDiv_append, tinyDiv_tinyScale]
    have hord_smul : ∀ iE : Fin 3, ∀ v ∈ (cE iE • tinyDiv (basisTinyB iE)).support, Stage2.ordAt v f_D = 0 :=
      fun iE v hv => (hf_on_B iE).1 v (Finsupp.mem_support_iff.mpr fun h0 =>
        Finsupp.mem_support_iff.mp hv (by simp [h0]))
    have hord_01 : ∀ v ∈ (cE 0 • tinyDiv (basisTinyB 0) + cE 1 • tinyDiv (basisTinyB 1)).support, Stage2.ordAt v f_D = 0 :=
      fun v hv => by rcases Finset.mem_union.mp (Finsupp.support_add hv) with h | h
                     · exact hord_smul 0 v h
                     · exact hord_smul 1 v h
    rw [hLE_div, log7_evalDiv_add hord_01 (hord_smul 2), log7_evalDiv_add (hord_smul 0) (hord_smul 1),
      log7_evalDiv_zsmul (cE 0) (hf_on_B 0).1, log7_evalDiv_zsmul (cE 1) (hf_on_B 1).1,
      log7_evalDiv_zsmul (cE 2) (hf_on_B 2).1]
    simp only [map_add, map_mul, map_intCast, (hf_on_B 0).2, (hf_on_B 1).2, (hf_on_B 2).2, Fin.sum_univ_three]
  -- Term 3: `log7 (evalDiv g_E D7.1)`
  have hT3 : PadicInt.toZModPow 5 (log7 (Stage2.evalDiv g_E D7.1)) =
      (if cE 0 + cE 1 + cE 2 = 0 then 0 else
        (659 * (cE 0 + cE 1 + cE 2) : ZMod (7 ^ 5)) *
          (log7RatioPt5 1 L1_list5 L0_list5 (ratPtCoords a).1 (ratPtCoords a).2.1 (ratPtCoords a).2.2 -
           log7RatioPt5 1 L1_list5 L0_list5 (ratPtCoords b).1 (ratPtCoords b).2.1 (ratPtCoords b).2.2)) +
      ∑ iE : Fin 3, if cE iE = 0 then 0 else
        (cE iE : ZMod (7 ^ 5)) *
          (chainBLogPt5 (chainFSteps5 iE) (chainFWB5 iE) (ratPtCoords a).1 (ratPtCoords a).2.1 (ratPtCoords a).2.2 -
           chainBLogPt5 (chainFSteps5 iE) (chainFWB5 iE) (ratPtCoords b).1 (ratPtCoords b).2.1 (ratPtCoords b).2.2) := by
    have hL10_term :
        (∀ v ∈ D7.1.support, Stage2.ordAt v (uL10Q7 ^ (659 * (cE 0 + cE 1 + cE 2))) = 0) ∧
        PadicInt.toZModPow 5 (log7 (Stage2.evalDiv (uL10Q7 ^ (659 * (cE 0 + cE 1 + cE 2))) D7.1)) =
          if cE 0 + cE 1 + cE 2 = 0 then 0 else
            (659 * (cE 0 + cE 1 + cE 2) : ZMod (7 ^ 5)) *
              (log7RatioPt5 1 L1_list5 L0_list5 (ratPtCoords a).1 (ratPtCoords a).2.1 (ratPtCoords a).2.2 -
               log7RatioPt5 1 L1_list5 L0_list5 (ratPtCoords b).1 (ratPtCoords b).2.1 (ratPtCoords b).2.2) := by
      by_cases hsum0 : cE 0 + cE 1 + cE 2 = 0
      · have he0 : 659 * (cE 0 + cE 1 + cE 2) = 0 := by rw [hsum0, mul_zero]
        rw [he0, zpow_zero, ite_eq_left_iff.mpr (fun hn => absurd hsum0 hn)]
        refine ⟨fun v _ => Stage2.ordAt_one v, ?_⟩
        have h1 : Stage2.evalDiv (1 : (Stage2.QfFuncField ℚ_[7])ˣ) D7.1 = 1 := by
          unfold Stage2.evalDiv; refine Finset.prod_eq_one fun v _ => ?_
          change (Stage2.normRes v 1) ^ (D7.1 v) = 1; rw [Stage2.normRes_one, one_zpow]
        rw [h1, log7_one, map_zero]
      · have ha0 : a ≠ 0 := by
          intro ha0; subst ha0
          have hc0 : c ≠ 0 := hac.symm; have hd0 : d ≠ 0 := had.symm
          have hsc : ratPtBasisCoords c (0 : Fin 3).castSucc + ratPtBasisCoords c (1 : Fin 3).castSucc +
              ratPtBasisCoords c (2 : Fin 3).castSucc = 1 := by
            fin_cases c <;> first | exact absurd rfl hc0 | exact absurd rfl hc3 | decide
          have hsd : ratPtBasisCoords d (0 : Fin 3).castSucc + ratPtBasisCoords d (1 : Fin 3).castSucc +
              ratPtBasisCoords d (2 : Fin 3).castSucc = 1 := by
            fin_cases d <;> first | exact absurd rfl hd0 | exact absurd rfl hd3 | decide
          exact hsum0 (by dsimp only [cE]; omega)
        have hb0 : b ≠ 0 := by
          intro hb0; subst hb0
          have hc0 : c ≠ 0 := hbc.symm; have hd0 : d ≠ 0 := hbd.symm
          have hsc : ratPtBasisCoords c (0 : Fin 3).castSucc + ratPtBasisCoords c (1 : Fin 3).castSucc +
              ratPtBasisCoords c (2 : Fin 3).castSucc = 1 := by
            fin_cases c <;> first | exact absurd rfl hc0 | exact absurd rfl hc3 | decide
          have hsd : ratPtBasisCoords d (0 : Fin 3).castSucc + ratPtBasisCoords d (1 : Fin 3).castSucc +
              ratPtBasisCoords d (2 : Fin 3).castSucc = 1 := by
            fin_cases d <;> first | exact absurd rfl hd0 | exact absurd rfl hd3 | decide
          exact hsum0 (by dsimp only [cE]; omega)
        have haL := toZModPow5_log7_uL10_at_ratPt ha0
        have hbL := toZModPow5_log7_uL10_at_ratPt hb0
        have hord_D : ∀ v ∈ D7.1.support, Stage2.ordAt v uL10Q7 = 0 := fun v hv => by
          rw [hD7_val] at hv
          rcases Finset.mem_union.mp (Finsupp.support_sub hv) with h1 | h2
          · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]; exact haL.1
          · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; exact hbL.1
        refine ⟨fun v hv => by rw [Stage2.ordAt_zpow, hord_D v hv, mul_zero], ?_⟩
        rw [ite_eq_right_iff.mpr (fun h => absurd h hsum0), log7_evalDiv_zpow hord_D, hD7_val,
          log7_evalDiv_sub
            (fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact haL.1)
            (fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact hbL.1),
          map_mul, map_sub, map_intCast, haL.2, hbL.2]
        push_cast; rfl
    have hB_term : ∀ iE : Fin 3,
        (∀ v ∈ D7.1.support, Stage2.ordAt v (basisUChainB iE ^ cE iE) = 0) ∧
        PadicInt.toZModPow 5 (log7 (Stage2.evalDiv (basisUChainB iE ^ cE iE) D7.1)) =
          if cE iE = 0 then 0 else
            (cE iE : ZMod (7 ^ 5)) *
              (chainBLogPt5 (chainFSteps5 iE) (chainFWB5 iE) (ratPtCoords a).1 (ratPtCoords a).2.1 (ratPtCoords a).2.2 -
               chainBLogPt5 (chainFSteps5 iE) (chainFWB5 iE) (ratPtCoords b).1 (ratPtCoords b).2.1 (ratPtCoords b).2.2) := by
      intro iE
      by_cases hc0 : cE iE = 0
      · rw [hc0, zpow_zero, ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        refine ⟨fun v _ => Stage2.ordAt_one v, ?_⟩
        have h1 : Stage2.evalDiv (1 : (Stage2.QfFuncField ℚ_[7])ˣ) D7.1 = 1 := by
          unfold Stage2.evalDiv; refine Finset.prod_eq_one fun v _ => ?_
          change (Stage2.normRes v 1) ^ (D7.1 v) = 1; rw [Stage2.normRes_one, one_zpow]
        rw [h1, log7_one, map_zero]
      · rcases hact iE hc0 with ⟨hfa, hWBa, hfb, hWBb⟩
        have haB := toZModPow5_log7_uChainB_at_ratPt iE a hfa hWBa
        have hbB := toZModPow5_log7_uChainB_at_ratPt iE b hfb hWBb
        have hord_D : ∀ v ∈ D7.1.support, Stage2.ordAt v (basisUChainB iE) = 0 := fun v hv => by
          rw [hD7_val] at hv
          rcases Finset.mem_union.mp (Finsupp.support_sub hv) with h1 | h2
          · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]; exact haB.1
          · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; exact hbB.1
        refine ⟨fun v hv => by rw [Stage2.ordAt_zpow, hord_D v hv, mul_zero], ?_⟩
        rw [ite_eq_right_iff.mpr (fun h => absurd h hc0), log7_evalDiv_zpow hord_D, hD7_val,
          log7_evalDiv_sub
            (fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact haB.1)
            (fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact hbB.1),
          map_mul, map_sub, map_intCast, haB.2, hbB.2]
    have ho01 : ∀ v ∈ D7.1.support, Stage2.ordAt v (basisUChainB 0 ^ cE 0 * basisUChainB 1 ^ cE 1) = 0 :=
      fun v hv => by rw [Stage2.ordAt_mul, (hB_term 0).1 v hv, (hB_term 1).1 v hv, add_zero]
    have ho012 : ∀ v ∈ D7.1.support,
        Stage2.ordAt v (basisUChainB 0 ^ cE 0 * basisUChainB 1 ^ cE 1 * basisUChainB 2 ^ cE 2) = 0 :=
      fun v hv => by rw [Stage2.ordAt_mul, ho01 v hv, (hB_term 2).1 v hv, add_zero]
    change PadicInt.toZModPow 5 (log7 (Stage2.evalDiv
      (uL10Q7 ^ (659 * (cE 0 + cE 1 + cE 2)) *
        (basisUChainB 0 ^ cE 0 * basisUChainB 1 ^ cE 1 * basisUChainB 2 ^ cE 2)) D7.1)) = _
    rw [log7_evalDiv_mul hL10_term.1 ho012, log7_evalDiv_mul ho01 (hB_term 2).1,
      log7_evalDiv_mul (hB_term 0).1 (hB_term 1).1,
      map_add, map_add, map_add, hL10_term.2, (hB_term 0).2, (hB_term 1).2, (hB_term 2).2,
      Fin.sum_univ_three]
  rw [hT1, hT2, hT3]
  rfl

/-! ## Section 5: Exact Global Height Matrix Verification mod `7^5` (All 8 Pairs) -/

/-- Exact mod-`7^5` unit checks for `chainB` at rational points `P_p` with `p ≠ P_{iE}`. -/
private theorem unit_mod7_fSteps_pt_D1 {p : Fin 5} (hp : p ≠ 1) (k : Fin 14) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 6 (chainFSteps5 0 k) (ratPtCoords p).1 (ratPtCoords p).2.1 (ratPtCoords p).2.2) ≠ 0 := by
  fin_cases p
  · fin_cases k <;> decide +kernel
  · exact absurd rfl hp
  · fin_cases k <;> decide +kernel
  · fin_cases k <;> decide +kernel
  · fin_cases k <;> decide +kernel

private theorem unit_mod7_fSteps_pt_D2 {p : Fin 5} (hp : p ≠ 2) (k : Fin 14) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 6 (chainFSteps5 1 k) (ratPtCoords p).1 (ratPtCoords p).2.1 (ratPtCoords p).2.2) ≠ 0 := by
  fin_cases p
  · fin_cases k <;> decide +kernel
  · fin_cases k <;> decide +kernel
  · exact absurd rfl hp
  · fin_cases k <;> decide +kernel
  · fin_cases k <;> decide +kernel

private theorem unit_mod7_fSteps_pt_D4 {p : Fin 5} (hp : p ≠ 4) (k : Fin 14) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 6 (chainFSteps5 2 k) (ratPtCoords p).1 (ratPtCoords p).2.1 (ratPtCoords p).2.2) ≠ 0 := by
  fin_cases p
  · fin_cases k <;> decide +kernel
  · fin_cases k <;> decide +kernel
  · fin_cases k <;> decide +kernel
  · fin_cases k <;> decide +kernel
  · exact absurd rfl hp

private theorem unit_mod7_fWB_pt (iE : Fin 3) (p : Fin 5) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 4 (chainFWB5 iE) (ratPtCoords p).1 (ratPtCoords p).2.1 (ratPtCoords p).2.2) ≠ 0 := by
  fin_cases iE <;> fin_cases p <;> decide +kernel

private theorem hact_of_disj {a b c d : Fin 5}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hc3 : c ≠ 3) (hd3 : d ≠ 3)
    (iE : Fin 3) (hce : ratPtBasisCoords c iE.castSucc - ratPtBasisCoords d iE.castSucc ≠ 0) :
    (∀ k : Fin 14, ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 6 (chainFSteps5 iE k) (ratPtCoords a).1 (ratPtCoords a).2.1 (ratPtCoords a).2.2) ≠ 0) ∧
    (ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 4 (chainFWB5 iE) (ratPtCoords a).1 (ratPtCoords a).2.1 (ratPtCoords a).2.2) ≠ 0) ∧
    (∀ k : Fin 14, ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 6 (chainFSteps5 iE k) (ratPtCoords b).1 (ratPtCoords b).2.1 (ratPtCoords b).2.2) ≠ 0) ∧
    (ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListPt5 4 (chainFWB5 iE) (ratPtCoords b).1 (ratPtCoords b).2.1 (ratPtCoords b).2.2) ≠ 0) := by
  fin_cases iE
  · have ha1 : a ≠ 1 := fun h => by subst h; fin_cases c <;> fin_cases d <;> simp_all [ratPtBasisCoords]
    have hb1 : b ≠ 1 := fun h => by subst h; fin_cases c <;> fin_cases d <;> simp_all [ratPtBasisCoords]
    exact ⟨unit_mod7_fSteps_pt_D1 ha1, unit_mod7_fWB_pt 0 a, unit_mod7_fSteps_pt_D1 hb1, unit_mod7_fWB_pt 0 b⟩
  · have ha2 : a ≠ 2 := fun h => by subst h; fin_cases c <;> fin_cases d <;> simp_all [ratPtBasisCoords]
    have hb2 : b ≠ 2 := fun h => by subst h; fin_cases c <;> fin_cases d <;> simp_all [ratPtBasisCoords]
    exact ⟨unit_mod7_fSteps_pt_D2 ha2, unit_mod7_fWB_pt 1 a, unit_mod7_fSteps_pt_D2 hb2, unit_mod7_fWB_pt 1 b⟩
  · have ha4 : a ≠ 4 := fun h => by subst h; fin_cases c <;> fin_cases d <;> simp_all [ratPtBasisCoords]
    have hb4 : b ≠ 4 := fun h => by subst h; fin_cases c <;> fin_cases d <;> simp_all [ratPtBasisCoords]
    exact ⟨unit_mod7_fSteps_pt_D4 ha4, unit_mod7_fWB_pt 2 a, unit_mod7_fSteps_pt_D4 hb4, unit_mod7_fWB_pt 2 b⟩

-- Precomputed mod-`7^5` evaluation tables (each constant verified once by `decide +kernel`).
private def pairTinyConst (iD iE : Fin 3) : ZMod (7 ^ 5) :=
  match iD, iE with
  | 0, 0 => 13916 | 0, 1 => 8281 | 0, 2 => 8869
  | 1, 0 => 12446 | 1, 1 => 3234 | 1, 2 => 7889
  | 2, 0 => 14602 | 2, 1 => 9457 | 2, 2 => 11662

private theorem pairTinyMod5_eq (iD iE : Fin 3) : pairTinyMod5 iD iE = pairTinyConst iD iE := by
  fin_cases iD <;> fin_cases iE <;> decide +kernel

private def chainADiskConst (iD iE s : Fin 3) : ZMod (7 ^ 5) :=
  match iD, iE, s with
  | 0, 0, 0 => 9177  | 0, 0, 1 => 1799  | 0, 0, 2 => 16184
  | 0, 1, 0 => 15190 | 0, 1, 1 => 5222  | 0, 1, 2 => 15358
  | 0, 2, 0 => 1624  | 0, 2, 1 => 8491  | 0, 2, 2 => 13153
  | 1, 0, 0 => 4382  | 1, 0, 1 => 8855  | 1, 0, 2 => 11613
  | 1, 1, 0 => 5292  | 1, 1, 1 => 13993 | 1, 1, 2 => 833
  | 1, 2, 0 => 4396  | 1, 2, 1 => 13636 | 1, 2, 2 => 8379
  | 2, 0, 0 => 6496  | 2, 0, 1 => 7581  | 2, 0, 2 => 5677
  | 2, 1, 0 => 4655  | 2, 1, 1 => 13552 | 2, 1, 2 => 12852
  | 2, 2, 0 => 8540  | 2, 2, 1 => 12999 | 2, 2, 2 => 7266

private theorem chainADisk_eq_000 : chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) (diskB3B 0) (chainCB 0 0) = 9177 := by decide +kernel
private theorem chainADisk_eq_001 : chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) (diskB3B 1) (chainCB 0 1) = 1799 := by decide +kernel
private theorem chainADisk_eq_002 : chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) (diskB3B 2) (chainCB 0 2) = 16184 := by decide +kernel
private theorem chainADisk_eq_010 : chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) (diskB3B 0) (chainCB 1 0) = 15190 := by decide +kernel
private theorem chainADisk_eq_011 : chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) (diskB3B 1) (chainCB 1 1) = 5222 := by decide +kernel
private theorem chainADisk_eq_012 : chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) (diskB3B 2) (chainCB 1 2) = 15358 := by decide +kernel
private theorem chainADisk_eq_020 : chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) (diskB3B 0) (chainCB 2 0) = 1624 := by decide +kernel
private theorem chainADisk_eq_021 : chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) (diskB3B 1) (chainCB 2 1) = 8491 := by decide +kernel
private theorem chainADisk_eq_022 : chainALogDisk5 (chainFSteps5 0) (chainFWA5 0) (diskB3B 2) (chainCB 2 2) = 13153 := by decide +kernel
private theorem chainADisk_eq_100 : chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) (diskB3B 0) (chainCB 0 0) = 4382 := by decide +kernel
private theorem chainADisk_eq_101 : chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) (diskB3B 1) (chainCB 0 1) = 8855 := by decide +kernel
private theorem chainADisk_eq_102 : chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) (diskB3B 2) (chainCB 0 2) = 11613 := by decide +kernel
private theorem chainADisk_eq_110 : chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) (diskB3B 0) (chainCB 1 0) = 5292 := by decide +kernel
private theorem chainADisk_eq_111 : chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) (diskB3B 1) (chainCB 1 1) = 13993 := by decide +kernel
private theorem chainADisk_eq_112 : chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) (diskB3B 2) (chainCB 1 2) = 833 := by decide +kernel
private theorem chainADisk_eq_120 : chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) (diskB3B 0) (chainCB 2 0) = 4396 := by decide +kernel
private theorem chainADisk_eq_121 : chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) (diskB3B 1) (chainCB 2 1) = 13636 := by decide +kernel
private theorem chainADisk_eq_122 : chainALogDisk5 (chainFSteps5 1) (chainFWA5 1) (diskB3B 2) (chainCB 2 2) = 8379 := by decide +kernel
private theorem chainADisk_eq_200 : chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) (diskB3B 0) (chainCB 0 0) = 6496 := by decide +kernel
private theorem chainADisk_eq_201 : chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) (diskB3B 1) (chainCB 0 1) = 7581 := by decide +kernel
private theorem chainADisk_eq_202 : chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) (diskB3B 2) (chainCB 0 2) = 5677 := by decide +kernel
private theorem chainADisk_eq_210 : chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) (diskB3B 0) (chainCB 1 0) = 4655 := by decide +kernel
private theorem chainADisk_eq_211 : chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) (diskB3B 1) (chainCB 1 1) = 13552 := by decide +kernel
private theorem chainADisk_eq_212 : chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) (diskB3B 2) (chainCB 1 2) = 12852 := by decide +kernel
private theorem chainADisk_eq_220 : chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) (diskB3B 0) (chainCB 2 0) = 8540 := by decide +kernel
private theorem chainADisk_eq_221 : chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) (diskB3B 1) (chainCB 2 1) = 12999 := by decide +kernel
private theorem chainADisk_eq_222 : chainALogDisk5 (chainFSteps5 2) (chainFWA5 2) (diskB3B 2) (chainCB 2 2) = 7266 := by decide +kernel

private theorem chainADisk_eq (iD iE s : Fin 3) :
    chainALogDisk5 (chainFSteps5 iD) (chainFWA5 iD) (diskB3B s) (chainCB iE s) = chainADiskConst iD iE s := by
  fin_cases iD <;> fin_cases iE <;> fin_cases s
  · exact chainADisk_eq_000
  · exact chainADisk_eq_001
  · exact chainADisk_eq_002
  · exact chainADisk_eq_010
  · exact chainADisk_eq_011
  · exact chainADisk_eq_012
  · exact chainADisk_eq_020
  · exact chainADisk_eq_021
  · exact chainADisk_eq_022
  · exact chainADisk_eq_100
  · exact chainADisk_eq_101
  · exact chainADisk_eq_102
  · exact chainADisk_eq_110
  · exact chainADisk_eq_111
  · exact chainADisk_eq_112
  · exact chainADisk_eq_120
  · exact chainADisk_eq_121
  · exact chainADisk_eq_122
  · exact chainADisk_eq_200
  · exact chainADisk_eq_201
  · exact chainADisk_eq_202
  · exact chainADisk_eq_210
  · exact chainADisk_eq_211
  · exact chainADisk_eq_212
  · exact chainADisk_eq_220
  · exact chainADisk_eq_221
  · exact chainADisk_eq_222

private def logChainAConst (iD iE : Fin 3) : ZMod (7 ^ 5) :=
  match iD, iE with
  | 0, 0 => 10353 | 0, 1 => 2156  | 0, 2 => 6461
  | 1, 0 => 8043  | 1, 1 => 3311  | 1, 2 => 9604
  | 2, 0 => 2947  | 2, 1 => 14252 | 2, 2 => 11998

private theorem logChainAOnB5_eq (iD iE : Fin 3) : logChainAOnB5 iD iE = logChainAConst iD iE := by
  unfold logChainAOnB5
  simp only [chainADisk_eq]
  fin_cases iD <;> fin_cases iE <;> decide

private def logL10BConst (iE : Fin 3) : ZMod (7 ^ 5) :=
  match iE with | 0 => 14308 | 1 => 4501 | 2 => 6265

private theorem logL10OnB5_eq (iE : Fin 3) : logL10OnB5 iE = logL10BConst iE := by
  fin_cases iE <;> decide +kernel

private def logGrelBConst (iE : Fin 3) : ZMod (7 ^ 5) :=
  match iE with | 0 => 2674 | 1 => 6384 | 2 => 9807

private theorem logGrelOnB5_eq (iE : Fin 3) : logGrelOnB5 iE = logGrelBConst iE := by
  fin_cases iE <;> decide +kernel

private theorem chainBLogPt5_eq_0_0 : chainBLogPt5 (chainFSteps5 0) (chainFWB5 0) 1 0 0 = 13391 := by decide +kernel
private theorem chainBLogPt5_eq_0_2 : chainBLogPt5 (chainFSteps5 0) (chainFWB5 0) 1 1 0 = 15309 := by decide +kernel
private theorem chainBLogPt5_eq_0_3 : chainBLogPt5 (chainFSteps5 0) (chainFWB5 0) 1 0 1 = 4389 := by decide +kernel
private theorem chainBLogPt5_eq_0_4 : chainBLogPt5 (chainFSteps5 0) (chainFWB5 0) 1 1 1 = 8932 := by decide +kernel
private theorem chainBLogPt5_eq_1_0 : chainBLogPt5 (chainFSteps5 1) (chainFWB5 1) 1 0 0 = 12635 := by decide +kernel
private theorem chainBLogPt5_eq_1_1 : chainBLogPt5 (chainFSteps5 1) (chainFWB5 1) 0 1 0 = 16758 := by decide +kernel
private theorem chainBLogPt5_eq_1_3 : chainBLogPt5 (chainFSteps5 1) (chainFWB5 1) 1 0 1 = 15785 := by decide +kernel
private theorem chainBLogPt5_eq_1_4 : chainBLogPt5 (chainFSteps5 1) (chainFWB5 1) 1 1 1 = 1393 := by decide +kernel
private theorem chainBLogPt5_eq_2_0 : chainBLogPt5 (chainFSteps5 2) (chainFWB5 2) 1 0 0 = 2422 := by decide +kernel
private theorem chainBLogPt5_eq_2_1 : chainBLogPt5 (chainFSteps5 2) (chainFWB5 2) 0 1 0 = 3850 := by decide +kernel
private theorem chainBLogPt5_eq_2_2 : chainBLogPt5 (chainFSteps5 2) (chainFWB5 2) 1 1 0 = 9548 := by decide +kernel
private theorem chainBLogPt5_eq_2_3 : chainBLogPt5 (chainFSteps5 2) (chainFWB5 2) 1 0 1 = 9933 := by decide +kernel

private theorem logL10Pt5_eq_1 : log7RatioPt5 1 L1_list5 L0_list5 0 1 0 = 0 := by decide +kernel
private theorem logL10Pt5_eq_2 : log7RatioPt5 1 L1_list5 L0_list5 1 1 0 = 10570 := by decide +kernel
private theorem logL10Pt5_eq_3 : log7RatioPt5 1 L1_list5 L0_list5 1 0 1 = 12082 := by decide +kernel
private theorem logL10Pt5_eq_4 : log7RatioPt5 1 L1_list5 L0_list5 1 1 1 = 10962 := by decide +kernel

/-- Exact mod-`7^5` value of `-h7Loc (P₁ - P₀) (P₄ - P₂)` = `11865`. -/
theorem h7Loc_P1P0_P4P2_mod5 :
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P1_pt ℚ) (Stage2.P0_pt ℚ))
      (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P2_pt ℚ))) = 11865 := by
  change PadicInt.toZModPow 5 (-h7Loc (divDiffPt (ratPtQ 1) (ratPtQ 0)) (divDiffPt (ratPtQ 4) (ratPtQ 2))) = _
  rw [toZModPow5_neg_h7Loc_ratPts (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hact_of_disj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
  simp only [negH7LocMod5, pairTinyMod5_eq, logChainAOnB5_eq, logL10OnB5_eq, logGrelOnB5_eq,
    Fin.sum_univ_three, ratPtCoords, ratPtBasisCoords,
    chainBLogPt5_eq_1_1, chainBLogPt5_eq_1_0, chainBLogPt5_eq_2_1, chainBLogPt5_eq_2_0]
  decide

/-- Exact mod-`7^5` value of `-h7Loc (P₂ - P₀) (P₄ - P₁)` = `11858`. -/
theorem h7Loc_P2P0_P4P1_mod5 :
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P2_pt ℚ) (Stage2.P0_pt ℚ))
      (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P1_pt ℚ))) = 11858 := by
  change PadicInt.toZModPow 5 (-h7Loc (divDiffPt (ratPtQ 2) (ratPtQ 0)) (divDiffPt (ratPtQ 4) (ratPtQ 1))) = _
  rw [toZModPow5_neg_h7Loc_ratPts (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hact_of_disj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
  simp only [negH7LocMod5, pairTinyMod5_eq, logChainAOnB5_eq, logL10OnB5_eq, logGrelOnB5_eq,
    Fin.sum_univ_three, ratPtCoords, ratPtBasisCoords,
    chainBLogPt5_eq_0_2, chainBLogPt5_eq_0_0, chainBLogPt5_eq_2_2, chainBLogPt5_eq_2_0]
  decide

/-- Exact mod-`7^5` value of `-h7Loc (P₄ - P₀) (P₂ - P₁)` = `16800`. -/
theorem h7Loc_P4P0_P2P1_mod5 :
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P0_pt ℚ))
      (divDiffPt (Stage2.P2_pt ℚ) (Stage2.P1_pt ℚ))) = 16800 := by
  change PadicInt.toZModPow 5 (-h7Loc (divDiffPt (ratPtQ 4) (ratPtQ 0)) (divDiffPt (ratPtQ 2) (ratPtQ 1))) = _
  rw [toZModPow5_neg_h7Loc_ratPts (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hact_of_disj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
  simp only [negH7LocMod5, pairTinyMod5_eq, logChainAOnB5_eq, logL10OnB5_eq, logGrelOnB5_eq,
    Fin.sum_univ_three, ratPtCoords, ratPtBasisCoords,
    chainBLogPt5_eq_0_4, chainBLogPt5_eq_0_0, chainBLogPt5_eq_1_4, chainBLogPt5_eq_1_0]
  decide

/-- Exact mod-`7^5` value of `-h7Loc (P₁ - P₀) (P₃ - P₂)` = `2884`. -/
theorem h7Loc_P1P0_P3P2_mod5 :
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P1_pt ℚ) (Stage2.P0_pt ℚ))
      (divDiffPt (Stage2.P3_pt ℚ) (Stage2.P2_pt ℚ))) = 2884 := by
  rw [h7Loc_symm]
  change PadicInt.toZModPow 5 (-h7Loc (divDiffPt (ratPtQ 3) (ratPtQ 2)) (divDiffPt (ratPtQ 1) (ratPtQ 0))) = _
  rw [toZModPow5_neg_h7Loc_ratPts (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hact_of_disj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
  simp only [negH7LocMod5, pairTinyMod5_eq, logChainAOnB5_eq, logL10OnB5_eq, logGrelOnB5_eq,
    Fin.sum_univ_three, ratPtCoords, ratPtBasisCoords,
    logL10Pt5_eq_3, logL10Pt5_eq_2, chainBLogPt5_eq_0_3, chainBLogPt5_eq_0_2]
  decide

/-- Exact mod-`7^5` value of `-h7Loc (P₂ - P₀) (P₃ - P₁)` = `16751`. -/
theorem h7Loc_P2P0_P3P1_mod5 :
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P2_pt ℚ) (Stage2.P0_pt ℚ))
      (divDiffPt (Stage2.P3_pt ℚ) (Stage2.P1_pt ℚ))) = 16751 := by
  rw [h7Loc_symm]
  change PadicInt.toZModPow 5 (-h7Loc (divDiffPt (ratPtQ 3) (ratPtQ 1)) (divDiffPt (ratPtQ 2) (ratPtQ 0))) = _
  rw [toZModPow5_neg_h7Loc_ratPts (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hact_of_disj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
  simp only [negH7LocMod5, pairTinyMod5_eq, logChainAOnB5_eq, logL10OnB5_eq, logGrelOnB5_eq,
    Fin.sum_univ_three, ratPtCoords, ratPtBasisCoords,
    logL10Pt5_eq_3, logL10Pt5_eq_1, chainBLogPt5_eq_1_3, chainBLogPt5_eq_1_1]
  decide

/-- Exact mod-`7^5` value of `-h7Loc (P₄ - P₀) (P₃ - P₁)` = `9310`. -/
theorem h7Loc_P4P0_P3P1_mod5 :
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P0_pt ℚ))
      (divDiffPt (Stage2.P3_pt ℚ) (Stage2.P1_pt ℚ))) = 9310 := by
  rw [h7Loc_symm]
  change PadicInt.toZModPow 5 (-h7Loc (divDiffPt (ratPtQ 3) (ratPtQ 1)) (divDiffPt (ratPtQ 4) (ratPtQ 0))) = _
  rw [toZModPow5_neg_h7Loc_ratPts (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hact_of_disj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
  simp only [negH7LocMod5, pairTinyMod5_eq, logChainAOnB5_eq, logL10OnB5_eq, logGrelOnB5_eq,
    Fin.sum_univ_three, ratPtCoords, ratPtBasisCoords,
    logL10Pt5_eq_3, logL10Pt5_eq_1, chainBLogPt5_eq_2_3, chainBLogPt5_eq_2_1]
  decide

/-- Exact mod-`7^5` value of `-h7Loc (P₃ - P₀) (P₄ - P₂)` = `4424`. -/
theorem h7Loc_P3P0_P4P2_mod5 :
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P3_pt ℚ) (Stage2.P0_pt ℚ))
      (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P2_pt ℚ))) = 4424 := by
  change PadicInt.toZModPow 5 (-h7Loc (divDiffPt (ratPtQ 3) (ratPtQ 0)) (divDiffPt (ratPtQ 4) (ratPtQ 2))) = _
  rw [toZModPow5_neg_h7Loc_ratPts (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hact_of_disj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
  simp only [negH7LocMod5, pairTinyMod5_eq, logChainAOnB5_eq, logL10OnB5_eq, logGrelOnB5_eq,
    Fin.sum_univ_three, ratPtCoords, ratPtBasisCoords,
    chainBLogPt5_eq_1_3, chainBLogPt5_eq_1_0, chainBLogPt5_eq_2_3, chainBLogPt5_eq_2_0]
  decide

/-- Exact mod-`7^5` value of `-h7Loc (P₁ - P₃) (P₄ - P₂)` = `7441`. -/
theorem h7Loc_P1P3_P4P2_mod5 :
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P1_pt ℚ) (Stage2.P3_pt ℚ))
      (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P2_pt ℚ))) = 7441 := by
  change PadicInt.toZModPow 5 (-h7Loc (divDiffPt (ratPtQ 1) (ratPtQ 3)) (divDiffPt (ratPtQ 4) (ratPtQ 2))) = _
  rw [toZModPow5_neg_h7Loc_ratPts (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hact_of_disj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
  simp only [negH7LocMod5, pairTinyMod5_eq, logChainAOnB5_eq, logL10OnB5_eq, logGrelOnB5_eq,
    Fin.sum_univ_three, ratPtCoords, ratPtBasisCoords,
    chainBLogPt5_eq_1_1, chainBLogPt5_eq_1_3, chainBLogPt5_eq_2_1, chainBLogPt5_eq_2_3]
  decide

/-- Bilinear pairing `u ⬝ᵥ (Gmat *ᵥ v)` predicted by `LocalPsiPoly.Gmat` on Mordell-Weil coordinates. -/
def gmatPairMod5 (u v : Fin 3 → ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  dotProduct u (Gmat *ᵥ v)

/-- **All 8 Global Height Matrix Pairings Match `LocalPsiPoly.Gmat` Modulo `7^5`**! -/
theorem h7Loc_all8_match_Gmat_mod5 :
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P1_pt ℚ) (Stage2.P0_pt ℚ))
        (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P2_pt ℚ))) = gmatPairMod5 ![1, 0, 0] ![0, -1, 1] ∧
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P2_pt ℚ) (Stage2.P0_pt ℚ))
        (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P1_pt ℚ))) = gmatPairMod5 ![0, 1, 0] ![-1, 0, 1] ∧
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P0_pt ℚ))
        (divDiffPt (Stage2.P2_pt ℚ) (Stage2.P1_pt ℚ))) = gmatPairMod5 ![0, 0, 1] ![-1, 1, 0] ∧
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P1_pt ℚ) (Stage2.P0_pt ℚ))
        (divDiffPt (Stage2.P3_pt ℚ) (Stage2.P2_pt ℚ))) = gmatPairMod5 ![1, 0, 0] ![-2, -2, 3] ∧
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P2_pt ℚ) (Stage2.P0_pt ℚ))
        (divDiffPt (Stage2.P3_pt ℚ) (Stage2.P1_pt ℚ))) = gmatPairMod5 ![0, 1, 0] ![-3, -1, 3] ∧
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P0_pt ℚ))
        (divDiffPt (Stage2.P3_pt ℚ) (Stage2.P1_pt ℚ))) = gmatPairMod5 ![0, 0, 1] ![-3, -1, 3] ∧
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P3_pt ℚ) (Stage2.P0_pt ℚ))
        (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P2_pt ℚ))) = gmatPairMod5 ![-2, -1, 3] ![0, -1, 1] ∧
    PadicInt.toZModPow 5 (-h7Loc (divDiffPt (Stage2.P1_pt ℚ) (Stage2.P3_pt ℚ))
        (divDiffPt (Stage2.P4_pt ℚ) (Stage2.P2_pt ℚ))) = gmatPairMod5 ![3, 1, -3] ![0, -1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h7Loc_P1P0_P4P2_mod5]; decide
  · rw [h7Loc_P2P0_P4P1_mod5]; decide
  · rw [h7Loc_P4P0_P2P1_mod5]; decide
  · rw [h7Loc_P1P0_P3P2_mod5]; decide
  · rw [h7Loc_P2P0_P3P1_mod5]; decide
  · rw [h7Loc_P4P0_P3P1_mod5]; decide
  · rw [h7Loc_P3P0_P4P2_mod5]; decide
  · rw [h7Loc_P1P3_P4P2_mod5]; decide

end BdmtvSplitCartan13.Stage4

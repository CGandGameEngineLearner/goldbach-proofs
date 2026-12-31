import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.FiniteFields
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindDiff
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalBaseChange
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalShift
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalDecomp
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTLau
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTInf
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTQuad
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTFiber

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height GRT Assembly and Abel Theorem for Tiny Principal Divisors

1. Infinite-place characterization `evalPS_zPS_eq_zero_iff` and `ptPlace_diskParamPt_inf`.
2. Affine denominator control `exists_denom_fin_mul_mem_affRing` and regularity of `etaRatioFunc`
   at every finite place over `ℚ_[7]` (`ordAt_etaRatioFunc_nonneg_of_fin_over_Q7`).
3. Power and truncated-logarithm Global Residue Theorems `grt_pow_omega`, `grt_pow_eta`,
   `grt_logTrunc_omega`, `grt_logTrunc_eta`.
4. Multi-pair annulus log-residue theorem `Ann7.annulus_log_residue_multi_eq_neg_intPS`.
5. Abel theorem for tiny principal divisors: `abel_tiny_principal`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical
open Filter

/-- Explicit `Fintype` instance on `Disk11`. -/
instance : Fintype Disk11 where
  elems := {.P0, .P1, .P2, .P3, .P4, .P5, .P6, .V0, .V1, .V2, .V3}
  complete Q := by cases Q <;> simp

/-! ## Section 1: Infinite-Place Characterization of `diskParamPt Q m` -/

theorem ptPlace_diskParamPt_inf (p : Stage2.InfPlace) :
    Stage2.ptPlace (diskParamPt (infPlaceToDisk p) 0) = Stage2.Place.inf p := by
  have hev0 : ∀ f : PowerSeries ℤ_[7],
      evalPS (7 * (0 : ℤ_[7])) (dvd_mul_right 7 0) f = PowerSeries.coeff 0 f := fun f => by
    change evalPSFun (7 * 0) f = _
    rw [mul_zero, evalPSFun_zero_arg, PowerSeries.coeff_zero_eq_constantCoeff]
  cases p with
  | P0 =>
    have hpt : diskParamPt .P0 0 = Stage2.P0_pt ℚ_[7] := by
      unfold diskParamPt Stage2.P0_pt; rw [Stage2.mkPt_eq_iff]
      refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩
      · have h := (diskSpec .P0).coeff0_coords.1
        change ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec .P0).xPS : ℤ_[7]) : ℚ_[7]) = 1 * 1
        rw [hev0, h]; simp [diskSpec]
      · have h := (diskSpec .P0).coeff0_coords.2.1
        change ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec .P0).yPS : ℤ_[7]) : ℚ_[7]) = 1 * 0
        rw [hev0, h]; simp [diskSpec]
      · have h := (diskSpec .P0).coeff0_coords.2.2
        change ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec .P0).zPS : ℤ_[7]) : ℚ_[7]) = 1 * 0
        rw [hev0, h]; simp [diskSpec]
    change Stage2.ptPlace (diskParamPt .P0 0) = _
    rw [hpt]; exact Stage2.ptPlace_P0 ℚ_[7]
  | P1 =>
    have hpt : diskParamPt .P1 0 = Stage2.P1_pt ℚ_[7] := by
      unfold diskParamPt Stage2.P1_pt; rw [Stage2.mkPt_eq_iff]
      refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩
      · have h := (diskSpec .P1).coeff0_coords.1
        change ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec .P1).xPS : ℤ_[7]) : ℚ_[7]) = 1 * 0
        rw [hev0, h]; simp [diskSpec]
      · have h := (diskSpec .P1).coeff0_coords.2.1
        change ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec .P1).yPS : ℤ_[7]) : ℚ_[7]) = 1 * 1
        rw [hev0, h]; simp [diskSpec]
      · have h := (diskSpec .P1).coeff0_coords.2.2
        change ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec .P1).zPS : ℤ_[7]) : ℚ_[7]) = 1 * 0
        rw [hev0, h]; simp [diskSpec]
    change Stage2.ptPlace (diskParamPt .P1 0) = _
    rw [hpt]; exact Stage2.ptPlace_P1 ℚ_[7]
  | P2 =>
    have hpt : diskParamPt .P2 0 = Stage2.P2_pt ℚ_[7] := by
      unfold diskParamPt Stage2.P2_pt; rw [Stage2.mkPt_eq_iff]
      refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩
      · have h := (diskSpec .P2).coeff0_coords.1
        change ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec .P2).xPS : ℤ_[7]) : ℚ_[7]) = 1 * 1
        rw [hev0, h]; simp [diskSpec]
      · have h := (diskSpec .P2).coeff0_coords.2.1
        change ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec .P2).yPS : ℤ_[7]) : ℚ_[7]) = 1 * 1
        rw [hev0, h]; simp [diskSpec]
      · have h := (diskSpec .P2).coeff0_coords.2.2
        change ((evalPS (7 * 0) (dvd_mul_right 7 0) (diskSpec .P2).zPS : ℤ_[7]) : ℚ_[7]) = 1 * 0
        rw [hev0, h]; simp [diskSpec]
    change Stage2.ptPlace (diskParamPt .P2 0) = _
    rw [hpt]; exact Stage2.ptPlace_P2 ℚ_[7]

private lemma evalPS_X_mul_eq (m : ℤ_[7]) (u : PowerSeries ℤ_[7]) :
    evalPS (7 * m) (dvd_mul_right 7 m) (PowerSeries.X * u) =
      (7 * m) * evalPS (7 * m) (dvd_mul_right 7 m) u := by
  rw [map_mul, evalPS_X]

theorem evalPS_zPS_eq_zero_iff (Q : Disk11) (m : ℤ_[7]) :
    evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS = 0 ↔
      ∃ p : Stage2.InfPlace, Q = infPlaceToDisk p ∧ m = 0 := by
  constructor
  · intro hz0
    have hzc_all : PowerSeries.coeff 0 (diskSpec Q).zPS = (diskSpec Q).z0 :=
      (diskSpec Q).coeff0_coords.2.2
    have hmod_z : PadicInt.toZMod (diskSpec Q).z0 = (diskMod7Coords Q).2.2 :=
      (toZMod_diskSpec_coords Q).2.2
    have hmod : PadicInt.toZMod (PowerSeries.coeff 0 (diskSpec Q).zPS) = 0 := by
      have h1 := toZMod_evalPS (dvd_mul_right 7 m) (diskSpec Q).zPS
      rw [hz0, map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff] at h1
      exact h1.symm
    cases Q with
    | P0 =>
      refine ⟨.P0, rfl, ?_⟩
      -- `(diskSpec .P0).zPS = X^2 * u` with `u(0) = 1`!
      have hx : (diskSpec .P0).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
      have hy : (diskSpec .P0).yPS = PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
      have hQ0 : qfPoly (1 : PowerSeries ℤ_[7]) PowerSeries.X (diskSpec .P0).zPS = 0 := by
        have h := (diskSpec .P0).qfPoly_PS; rwa [hx, hy] at h
      have hzc0 : PowerSeries.coeff 0 (diskSpec .P0).zPS = 0 := by
        have h := (diskSpec .P0).coeff0_coords.2.2; simpa [diskSpec] using h
      have hmul0 : ∀ a b : PowerSeries ℤ_[7], PowerSeries.coeff 0 a = 0 → PowerSeries.coeff 0 b = 0 →
          PowerSeries.coeff 1 (a * b) = 0 := fun a b ha hb => by
        rw [ps_coeff_mul_eq_sum]; simp [Finset.sum_range_succ, ha, hb]
      have hzc1 : PowerSeries.coeff 1 (diskSpec .P0).zPS = 0 := by
        set z := (diskSpec .P0).zPS
        have hX0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℤ_[7]) = 0 := by simp
        have hc := congrArg (PowerSeries.coeff 1) hQ0
        have hz2_0 : PowerSeries.coeff 0 (z ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp [hzc0]
        have hz3_0 : PowerSeries.coeff 0 (z ^ 3) = 0 := by rw [pow_succ, PowerSeries.coeff_mul]; simp [hzc0]
        have hX2_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp
        have h2c : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (2 * f) = 2 * PowerSeries.coeff 1 f := fun f => by
          rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
        have h3c : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (3 * f) = 3 * PowerSeries.coeff 1 f := fun f => by
          rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
        simp only [qfPoly, one_pow, one_mul, mul_assoc, map_add, map_sub, map_zero, h2c, h3c,
          show PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 0 from by rw [sq]; exact hmul0 _ _ hX0 hX0,
          show PowerSeries.coeff 1 (z ^ 2) = 0 from by rw [sq]; exact hmul0 _ _ hzc0 hzc0,
          show PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 3) = 0 from by rw [pow_succ]; exact hmul0 _ _ hX2_0 hX0,
          hmul0 _ _ hX0 hz2_0,
          show PowerSeries.coeff 1 (z ^ 3) = 0 from by rw [pow_succ]; exact hmul0 _ _ hz2_0 hzc0,
          hmul0 _ _ hX2_0 hz2_0, hmul0 _ _ hX0 hz3_0,
          show PowerSeries.coeff 1 (z ^ 4) = 0 from by rw [pow_succ]; exact hmul0 _ _ hz3_0 hzc0] at hc
        linear_combination hc
      have hzc2 : PowerSeries.coeff 2 (diskSpec .P0).zPS = 1 := by
        set z := (diskSpec .P0).zPS
        have h01 : ∀ a b : PowerSeries ℤ_[7], PowerSeries.coeff 0 a = 0 → PowerSeries.coeff 1 a = 0 →
            PowerSeries.coeff 0 b = 0 → PowerSeries.coeff 2 (a * b) = 0 := fun a b ha0 ha1 hb0 => by
          rw [ps_coeff_mul_eq_sum]; simp [Finset.sum_range_succ, ha0, ha1, hb0]
        have hX0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℤ_[7]) = 0 := by simp
        have hX2_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp
        have hX2_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 0 := by rw [sq]; exact hmul0 _ _ hX0 hX0
        have hz2_0 : PowerSeries.coeff 0 (z ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp [hzc0]
        have hz2_1 : PowerSeries.coeff 1 (z ^ 2) = 0 := by rw [sq]; exact hmul0 _ _ hzc0 hzc0
        have hz3_0 : PowerSeries.coeff 0 (z ^ 3) = 0 := by rw [pow_succ, PowerSeries.coeff_mul]; simp [hzc0]
        have hz3_1 : PowerSeries.coeff 1 (z ^ 3) = 0 := by rw [pow_succ]; exact hmul0 _ _ hz2_0 hzc0
        have h2c : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 2 (2 * f) = 2 * PowerSeries.coeff 2 f := fun f => by
          rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
        have h3c : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 2 (3 * f) = 3 * PowerSeries.coeff 2 f := fun f => by
          rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
        have hX2_2 : PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 1 := by
          rw [PowerSeries.coeff_X_pow]; simp
        have hc := congrArg (PowerSeries.coeff 2) hQ0
        simp only [qfPoly, one_pow, one_mul, mul_assoc, map_add, map_sub, map_zero, h2c, h3c,
          hX2_2,
          show PowerSeries.coeff 2 (z ^ 2) = 0 from by rw [sq]; exact h01 _ _ hzc0 hzc1 hzc0,
          show PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℤ_[7]) ^ 3) = 0 from by rw [pow_succ]; exact h01 _ _ hX2_0 hX2_1 hX0,
          show PowerSeries.coeff 2 (PowerSeries.X * z ^ 2) = 0 from by rw [mul_comm]; exact h01 _ _ hz2_0 hz2_1 hX0,
          show PowerSeries.coeff 2 (z ^ 3) = 0 from by rw [pow_succ]; exact h01 _ _ hz2_0 hz2_1 hzc0,
          h01 _ _ hX2_0 hX2_1 hz2_0,
          show PowerSeries.coeff 2 (PowerSeries.X * z ^ 3) = 0 from by rw [mul_comm]; exact h01 _ _ hz3_0 hz3_1 hX0,
          show PowerSeries.coeff 2 (z ^ 4) = 0 from by rw [pow_succ]; exact h01 _ _ hz3_0 hz3_1 hzc0] at hc
        linear_combination hc
      let u : PowerSeries ℤ_[7] := PowerSeries.mk fun n => PowerSeries.coeff (n + 2) (diskSpec .P0).zPS
      have hz_eq : (diskSpec .P0).zPS = PowerSeries.X * (PowerSeries.X * u) := by
        apply PowerSeries.ext; intro n
        cases n with
        | zero => simp [hzc0]
        | succ k =>
          rw [PowerSeries.coeff_succ_X_mul]
          cases k with
          | zero => simp [hzc1]
          | succ j => rw [PowerSeries.coeff_succ_X_mul]; simp [u]
      have hu_ne : evalPS (7 * m) (dvd_mul_right 7 m) u ≠ 0 := by
        intro h0
        have hm := toZMod_evalPS (dvd_mul_right 7 m) u
        rw [h0, map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff] at hm
        simp [u, hzc2] at hm
      rw [hz_eq, evalPS_X_mul_eq, evalPS_X_mul_eq] at hz0
      have h7m : (7 : ℤ_[7]) * m = 0 := by
        rcases mul_eq_zero.mp hz0 with h | h
        · exact h
        · exact (mul_eq_zero.mp h).resolve_right hu_ne
      exact (mul_eq_zero.mp h7m).resolve_left (by norm_num)
    | P1 =>
      refine ⟨.P1, rfl, ?_⟩
      have hz : (diskSpec .P1).zPS = PowerSeries.X := by simp [diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW]
      rw [hz, evalPS_X] at hz0
      exact (mul_eq_zero.mp hz0).resolve_left (by norm_num)
    | P2 =>
      refine ⟨.P2, rfl, ?_⟩
      have hx : (diskSpec .P2).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
      have hy : (diskSpec .P2).yPS = 1 + PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
      have hQ0 : qfPoly (1 : PowerSeries ℤ_[7]) (1 + PowerSeries.X) (diskSpec .P2).zPS = 0 := by
        have h := (diskSpec .P2).qfPoly_PS; rwa [hx, hy] at h
      have hzc0 : PowerSeries.coeff 0 (diskSpec .P2).zPS = 0 := by
        have h := (diskSpec .P2).coeff0_coords.2.2; simpa [diskSpec] using h
      have hzc1 : PowerSeries.coeff 1 (diskSpec .P2).zPS = -1 := by
        set z := (diskSpec .P2).zPS
        have hmul0 : ∀ a b : PowerSeries ℤ_[7], PowerSeries.coeff 0 a = 0 → PowerSeries.coeff 0 b = 0 →
            PowerSeries.coeff 1 (a * b) = 0 := fun a b ha hb => by
          rw [ps_coeff_mul_eq_sum]; simp [Finset.sum_range_succ, ha, hb]
        have hz2_0 : PowerSeries.coeff 0 (z ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp [hzc0]
        have hz2_1 : PowerSeries.coeff 1 (z ^ 2) = 0 := by rw [sq]; exact hmul0 _ _ hzc0 hzc0
        have hz3_0 : PowerSeries.coeff 0 (z ^ 3) = 0 := by rw [pow_succ, PowerSeries.coeff_mul]; simp [hzc0]
        have hz3_1 : PowerSeries.coeff 1 (z ^ 3) = 0 := by rw [pow_succ]; exact hmul0 _ _ hz2_0 hzc0
        have hz4_1 : PowerSeries.coeff 1 (z ^ 4) = 0 := by rw [pow_succ]; exact hmul0 _ _ hz3_0 hzc0
        have hmul_z2 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (f * z ^ 2) = 0 := fun f => by
          rw [ps_coeff_mul_eq_sum]; simp [Finset.sum_range_succ, hz2_0, hz2_1]
        have hmul_z3 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (f * z ^ 3) = 0 := fun f => by
          rw [ps_coeff_mul_eq_sum]; simp [Finset.sum_range_succ, hz3_0, hz3_1]
        have hy2_1 : PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries ℤ_[7]) ^ 2) = 2 := by
          rw [sq, add_mul, mul_add, mul_add]; simp [PowerSeries.coeff_X, PowerSeries.coeff_one]; norm_num
        have hy3_1 : PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries ℤ_[7]) ^ 3) = 3 := by
          have : (1 + PowerSeries.X : PowerSeries ℤ_[7]) ^ 3 =
              1 + PowerSeries.C 3 * PowerSeries.X + PowerSeries.C 3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
            simp only [map_ofNat]; ring
          rw [this]; simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        have h2c : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (2 * f) = 2 * PowerSeries.coeff 1 f := fun f => by
          rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
        have h3c : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (3 * f) = 3 * PowerSeries.coeff 1 f := fun f => by
          rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
        have hc := congrArg (PowerSeries.coeff 1) hQ0
        simp only [qfPoly, one_pow, one_mul, mul_assoc, map_add, map_sub, map_zero, h2c, h3c,
          hy2_1, hy3_1, hz2_1, hmul_z2, hz3_1, hmul_z3, hz4_1] at hc
        linear_combination hc
      let u : PowerSeries ℤ_[7] := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (diskSpec .P2).zPS
      have hz_eq : (diskSpec .P2).zPS = PowerSeries.X * u := by
        apply PowerSeries.ext; intro n
        cases n with
        | zero => simp [hzc0]
        | succ k => rw [PowerSeries.coeff_succ_X_mul]; simp [u]
      have hu_ne : evalPS (7 * m) (dvd_mul_right 7 m) u ≠ 0 := by
        intro h0
        have hm := toZMod_evalPS (dvd_mul_right 7 m) u
        rw [h0, map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff] at hm
        simp [u, hzc1] at hm
      rw [hz_eq, evalPS_X_mul_eq] at hz0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_right hu_ne)).resolve_left (by norm_num)
    | P3 | P4 | P5 | P6 | V0 | V1 | V2 | V3 =>
      exfalso
      rw [hzc_all, hmod_z] at hmod
      revert hmod; decide
  · rintro ⟨p, rfl, rfl⟩
    change evalPSFun (7 * 0) _ = 0
    rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
    cases p with
    | P0 => have h := (diskSpec .P0).coeff0_coords.2.2; simpa [infPlaceToDisk, diskSpec] using h
    | P1 => have h := (diskSpec .P1).coeff0_coords.2.2; simpa [infPlaceToDisk, diskSpec] using h
    | P2 => have h := (diskSpec .P2).coeff0_coords.2.2; simpa [infPlaceToDisk, diskSpec] using h

/-! ## Section 2: Affine Denominators and Regularity of `etaRatioFunc` -/

/-- If `f_func` is a tiny principal function with divisor `∑ k ∈ I, ([P(m₁ k)] - [P(m₀ k)])`,
let `T_fin` be its affine poles `(Q_d k, m₀ k)` (`z(7 * m₀ k) ≠ 0`) and `S_y = T_fin.image yPt`.
Then `(∏ y0 ∈ S_y, (affY - y0) ^ I.card) * f_func ∈ QfAffRing ℚ_[7]`. -/
theorem exists_denom_fin_mul_mem_affRing {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7])
    (f : (Stage2.QfFuncField ℚ_[7])ˣ)
    (hf : Stage2.divFuncRaw f =
      ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) -
                Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ)))
    (S_y : Finset ℚ_[7])
    (hS_y : ∀ k ∈ I,
      evalPS (7 * m₀ k) (dvd_mul_right 7 (m₀ k)) (diskSpec (Q_d k)).zPS ≠ 0 →
      ((evalPS (7 * m₀ k) (dvd_mul_right 7 (m₀ k)) (diskSpec (Q_d k)).yPS : ℤ_[7]) : ℚ_[7]) /
      ((evalPS (7 * m₀ k) (dvd_mul_right 7 (m₀ k)) (diskSpec (Q_d k)).zPS : ℤ_[7]) : ℚ_[7]) ∈ S_y) :
    ∃ af : Stage2.QfAffRing ℚ_[7],
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7])
          (∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ I.card)) * f.val =
        algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) af := by
  let D_fin : Polynomial ℚ_[7] := ∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ I.card
  let D_aff : Stage2.QfAffRing ℚ_[7] := AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) D_fin
  let g : Stage2.QfFuncField ℚ_[7] := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) D_aff * f.val
  have hD_ne : D_aff ≠ 0 := by
    intro h0
    have hpoly : D_fin = 0 := by
      have hinj : Function.Injective (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7])) := by
        intro a b hab
        have h1 := congrArg (Stage2.affToFuncField ℚ_[7]) hab
        rw [Stage2.affToFuncField_of, Stage2.affToFuncField_of] at h1
        have h2 := RingHom.injective (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])) h1
        exact IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) h2
      exact hinj (h0.trans (map_zero _).symm)
    exact (Finset.prod_ne_zero_iff.mpr fun y0 _ => pow_ne_zero I.card (Polynomial.monic_X_sub_C y0).ne_zero) hpoly
  have hD_ff_ne : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) D_aff ≠ 0 :=
    fun h0 => hD_ne ((IsFractionRing.injective (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]))
      (h0.trans (map_zero _).symm))
  have hg_ne : g ≠ 0 := mul_ne_zero hD_ff_ne f.ne_zero
  suffices hmem : g ∈ (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])).range by
    rcases hmem with ⟨af, haf⟩; exact ⟨af, haf.symm⟩
  refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (Stage2.QfFuncField ℚ_[7]) g ?_
  intro w
  have hv_ne : w.valuation (Stage2.QfFuncField ℚ_[7]) g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg_ne
  rw [← WithZero.exp_log hv_ne, ← WithZero.exp_zero, WithZero.exp_le_exp]
  suffices hord : 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 g hg_ne) by
    change 0 ≤ -(w.valuation (Stage2.QfFuncField ℚ_[7]) g).log at hord; omega
  have hu_eq : Units.mk0 g hg_ne = Units.mk0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) D_aff) hD_ff_ne * f := by
    ext; rfl
  rw [hu_eq, Stage2.ordAt_mul]
  have hordD_nn : 0 ≤ Stage2.ordAt (Stage2.Place.fin w)
      (Units.mk0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) D_aff) hD_ff_ne) := by
    rw [Stage2.ordAt_fin_algebraMap w hD_ne]; exact Nat.cast_nonneg _
  have hsum_app : ∀ (s : Finset ι) (F : ι → Stage2.Div ℚ_[7]) (u : Stage2.Place ℚ_[7]),
      (∑ x ∈ s, F x) u = ∑ x ∈ s, F x u := fun s F u => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ihs => simp
  have hordf : Stage2.ordAt (Stage2.Place.fin w) f =
      ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) (Stage2.Place.fin w) -
                Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ) (Stage2.Place.fin w)) := by
    have h1 := congrFun (congrArg DFunLike.coe hf) (Stage2.Place.fin w)
    simpa only [Stage2.divFuncRaw_apply, hsum_app, Finsupp.sub_apply] using h1
  by_cases hhit : ∃ k ∈ I, Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k)) = Stage2.Place.fin w
  · rcases hhit with ⟨k0, hk0, hpl0⟩
    have hz0 : evalPS (7 * m₀ k0) (dvd_mul_right 7 (m₀ k0)) (diskSpec (Q_d k0)).zPS ≠ 0 := by
      intro hz
      rcases (evalPS_zPS_eq_zero_iff (Q_d k0) (m₀ k0)).mp hz with ⟨p, hQ, hm⟩
      rw [hQ, hm, ptPlace_diskParamPt_inf] at hpl0
      cases hpl0
    let y0 : ℚ_[7] :=
      ((evalPS (7 * m₀ k0) (dvd_mul_right 7 (m₀ k0)) (diskSpec (Q_d k0)).yPS : ℤ_[7]) : ℚ_[7]) /
      ((evalPS (7 * m₀ k0) (dvd_mul_right 7 (m₀ k0)) (diskSpec (Q_d k0)).zPS : ℤ_[7]) : ℚ_[7])
    have hy0_mem : y0 ∈ S_y := hS_y k0 hk0 hz0
    obtain ⟨_, _, hQ0, _, _, _, _, _, _, _, _, _, hpl_aff⟩ := disk_aff_ps_spec (Q_d k0) (m₀ k0) hz0
    rw [hpl_aff] at hpl0
    have hw_eq : w = Stage2.affPtSpectrum
        (((evalPS (7 * m₀ k0) (dvd_mul_right 7 (m₀ k0)) (diskSpec (Q_d k0)).xPS : ℤ_[7]) : ℚ_[7]) /
          ((evalPS (7 * m₀ k0) (dvd_mul_right 7 (m₀ k0)) (diskSpec (Q_d k0)).zPS : ℤ_[7]) : ℚ_[7])) y0 hQ0 := by
      cases hpl0; rfl
    have hlin_mem : Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 ∈ w.asIdeal := by
      rw [hw_eq]
      change Stage2.evAffPt _ y0 hQ0 (Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0) = 0
      rw [map_sub, Stage2.evAffPt_affY, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have hdvd_D : (Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0) ^ I.card ∣ D_aff := by
      have hdvd_p : (Polynomial.X - Polynomial.C y0) ^ I.card ∣ D_fin :=
        Finset.dvd_prod_of_mem _ hy0_mem
      rcases hdvd_p with ⟨q, hq⟩
      refine ⟨AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) q, ?_⟩
      change AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) D_fin = _
      rw [hq, map_mul, map_pow, map_sub]; rfl
    have hpow_mem : D_aff ∈ w.asIdeal ^ I.card := by
      rcases hdvd_D with ⟨q, hq⟩
      rw [hq]
      exact Ideal.mul_mem_right q _ (Ideal.pow_mem_pow hlin_mem I.card)
    have hordD_ge : (I.card : ℤ) ≤ Stage2.ordAt (Stage2.Place.fin w)
        (Units.mk0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) D_aff) hD_ff_ne) := by
      rw [Stage2.ordAt_fin_algebraMap w hD_ne]
      have hdvd_id : w.asIdeal ^ I.card ∣ Ideal.span ({D_aff} : Set (Stage2.QfAffRing ℚ_[7])) := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hpow_mem
      have hfm := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime)
        (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hD_ne)
      exact_mod_cast (hfm.pow_dvd_iff_le_multiplicity).mp hdvd_id
    have hordf_ge : -(I.card : ℤ) ≤ Stage2.ordAt (Stage2.Place.fin w) f := by
      rw [hordf]
      have hle : ∑ k ∈ I, (-1 : ℤ) ≤
          ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) (Stage2.Place.fin w) -
                    Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ) (Stage2.Place.fin w)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : 0 ≤ Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) (Stage2.Place.fin w) := by
          by_cases h : Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k)) = Stage2.Place.fin w <;> simp [h]
        have h2 : Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ) (Stage2.Place.fin w) ≤ 1 := by
          by_cases h : Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k)) = Stage2.Place.fin w <;> simp [h]
        omega
      simpa [Finset.sum_const] using hle
    omega
  · push Not at hhit
    have hordf_nn : 0 ≤ Stage2.ordAt (Stage2.Place.fin w) f := by
      rw [hordf]
      refine Finset.sum_nonneg fun k hk => ?_
      rw [Finsupp.single_eq_of_ne (hhit k hk).symm, sub_zero]
      by_cases h : Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k)) = Stage2.Place.fin w <;> simp [h]
    omega

/-- At any finite place `w` lying over `y0 ∈ ℚ_[7]` (`affY - y0 ∈ w.asIdeal`), `etaRatioFunc j` is regular! -/
theorem ordAt_etaRatioFunc_nonneg_of_fin_over_Q7
    (w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing ℚ_[7]))
    (y0 : ℚ_[7]) (hw_Y : Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 ∈ w.asIdeal)
    (j : Fin 3) (h0 : etaRatioFunc j ≠ 0) :
    0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (etaRatioFunc j) h0) := by
  have hL1_notMem : Stage2.affX ℚ_[7] + Stage2.affY ℚ_[7] + 1 ∉ w.asIdeal := by
    intro hmem
    have hq_mem : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) qInfY ∈ w.asIdeal := by
      rw [qInfY_in_affRing_eq, neg_mul]
      exact w.asIdeal.neg_mem (Ideal.mul_mem_right _ _ hmem)
    have hdiv := Polynomial.modByMonic_add_div qInfY (Polynomial.X - Polynomial.C y0)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
    have hmap := congrArg (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7])) hdiv
    rw [map_add, map_mul, map_sub] at hmap
    have hterm_mem : (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) Polynomial.X -
        AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C y0)) *
        AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (qInfY /ₘ (Polynomial.X - Polynomial.C y0)) ∈ w.asIdeal :=
      Ideal.mul_mem_right _ _ hw_Y
    have hc_mem : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C (qInfY.eval y0)) ∈ w.asIdeal := by
      have hsub := w.asIdeal.sub_mem hq_mem hterm_mem
      have heq : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) qInfY -
          (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) Polynomial.X -
            AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C y0)) *
            AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (qInfY /ₘ (Polynomial.X - Polynomial.C y0)) =
          AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C (qInfY.eval y0)) := by
        linear_combination -hmap
      rwa [heq] at hsub
    have h1_mem : (1 : Stage2.QfAffRing ℚ_[7]) ∈ w.asIdeal := by
      have hmul := Ideal.mul_mem_left w.asIdeal
        (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C (qInfY.eval y0)⁻¹)) hc_mem
      rwa [← map_mul, ← map_mul, inv_mul_cancel₀ (qInfY_eval_ne_zero y0), map_one, map_one] at hmul
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)
  let numAff : Stage2.QfAffRing ℚ_[7] := pEtaNum j (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7]) 1
  let denAff : Stage2.QfAffRing ℚ_[7] :=
    algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (etaDen : ℚ_[7]) * (Stage2.affX ℚ_[7] + Stage2.affY ℚ_[7] + 1) ^ 3
  have hden_notMem : denAff ∉ w.asIdeal := by
    intro hmem
    rcases w.isPrime.mem_or_mem hmem with he | hl
    · have h1_mem : (1 : Stage2.QfAffRing ℚ_[7]) ∈ w.asIdeal := by
        have hmul := Ideal.mul_mem_left w.asIdeal
          (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) ((etaDen : ℚ_[7])⁻¹)) he
        rwa [← map_mul, inv_mul_cancel₀ (by norm_num [etaDen]), map_one] at hmul
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)
    · exact hL1_notMem (w.isPrime.mem_of_pow_mem 3 hl)
  have hden_ne : denAff ≠ 0 := fun h0 => hden_notMem (h0 ▸ w.asIdeal.zero_mem)
  have hden_ff_ne : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) denAff ≠ 0 :=
    fun h0 => hden_ne ((IsFractionRing.injective (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]))
      (h0.trans (map_zero _).symm))
  have heta_eq : etaRatioFunc j =
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) numAff /
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) denAff := by
    dsimp only [etaRatioFunc, numAff, denAff]
    rw [map_pEtaNum, map_one, map_mul, map_pow, map_add, map_add, map_one,
      ← IsScalarTower.algebraMap_apply ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])]
  have hnum_ff_ne : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) numAff ≠ 0 := fun hz =>
    h0 (by rw [heta_eq, hz, zero_div])
  have hnum_ne' : numAff ≠ 0 := fun hz => hnum_ff_ne (by rw [hz, map_zero])
  have hu : Units.mk0 (etaRatioFunc j) h0 =
      Units.mk0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) numAff) hnum_ff_ne /
      Units.mk0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) denAff) hden_ff_ne := by
    ext; exact heta_eq
  rw [hu, Stage2.ordAt_div, Stage2.ordAt_fin_algebraMap w hnum_ne', Stage2.ordAt_fin_algebraMap w hden_ne]
  have hmult0 : multiplicity w.asIdeal (Ideal.span ({denAff} : Set (Stage2.QfAffRing ℚ_[7]))) = 0 := by
    by_contra hpos
    have hfm := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime)
      (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hden_ne)
    have hd := (hfm.pow_dvd_iff_le_multiplicity).mpr (show 1 ≤ multiplicity _ _ by omega)
    rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hd
    exact hden_notMem hd
  rw [hmult0]; omega

/-! ## Section 3: Power and Truncated-Log Global Residue Theorems -/

private lemma ptLaurentEmb_nonpole_res_zero {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7])
    (d : ℕ) (A B : Stage2.V d ℤ_[7]) (Q : Disk11)
    (uA uB : PowerSeries ℤ_[7])
    (huB : PadicInt.toZMod (PowerSeries.constantCoeff uB) ≠ 0)
    (_hA : evalV_PS d A Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uA)
    (hB : evalV_PS d B Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uB)
    (m : ℤ_[7]) (hm_not : m ∉ (I.filter (fun k => Q_d k = Q)).image m₀)
    (r : ℕ) (ω : PowerSeries ℤ_[7]) :
    let f_func : Stage2.QfFuncField ℚ_[7] :=
      Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) /
      Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B)
    (ptLaurentEmb Q m (f_func ^ r) *
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ω))).coeff (-1) = 0 := by
  intro f_func
  let IQ := I.filter (fun k => Q_d k = Q)
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
    ofPSQ.comp ((PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])).comp (shiftPS m))
  have hB0_ne : PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d B Q))) ≠ 0 := by
    rw [hB, map_mul, map_mul, map_mul, map_prod, map_prod, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk => ?_) ?_
    · rw [map_sub, shiftPS_X, shiftPS_C, map_sub, map_add, PowerSeries.map_X, PowerSeries.map_C, PowerSeries.map_C,
        map_sub, map_add, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C, zero_add]
      intro h0
      have h7 : (7 : ℤ_[7]) * m = 7 * m₀ k := PadicInt.coe_inj.mp (sub_eq_zero.mp h0)
      have hmeq : m₀ k = m := (mul_left_cancel₀ (show (7 : ℤ_[7]) ≠ 0 by norm_num) h7).symm
      exact hm_not (Finset.mem_image.mpr ⟨k, hk, hmeq⟩)
    · have hmod := toZMod_shiftPS m uB
      have hc0 := congrArg PowerSeries.constantCoeff hmod
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff] at hc0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff] at hc0
      intro h0
      have hZ : PowerSeries.constantCoeff (shiftPS m uB) = 0 := by
        apply PadicInt.coe_inj.mp
        have h1 : PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m uB)) =
            ((PowerSeries.constantCoeff (shiftPS m uB) : ℤ_[7]) : ℚ_[7]) :=
          (congrFun PowerSeries.coeff_zero_eq_constantCoeff _).symm.trans
            ((PowerSeries.coeff_map _ 0 _).trans
              (congrArg (algebraMap ℤ_[7] ℚ_[7]) (congrFun PowerSeries.coeff_zero_eq_constantCoeff _)))
        exact h1.symm.trans h0
      rw [hZ, map_zero] at hc0
      exact huB hc0.symm
  have hB_u : IsUnit (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d B Q))) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hB0_ne)
  have hf_eq : ptLaurentEmb Q m f_func =
      ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d A Q)) * hB_u.unit⁻¹.1) := by
    have hLHS : ptLaurentEmb Q m f_func =
        ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d A Q))) /
        ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d B Q))) := by
      dsimp only [f_func]
      rw [map_div₀, ptLaurentEmb_toFuncField_Z7, ptLaurentEmb_toFuncField_Z7,
        shiftPS_evalV_PS, shiftPS_evalV_PS,
        div_div_div_cancel_right₀ (pow_ne_zero d (disk_zPS_shift_Q7_ne_zero Q m))]
    rw [hLHS]
    have hBL : ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d B Q))) *
        ofPSQ hB_u.unit⁻¹.1 = 1 := by rw [← map_mul, hB_u.mul_val_inv, map_one]
    have hB_ne : ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d B Q))) ≠ 0 :=
      fun h0 => by rw [h0, zero_mul] at hBL; exact zero_ne_one hBL
    rw [div_eq_iff hB_ne, map_mul, mul_assoc, mul_comm (ofPSQ hB_u.unit⁻¹.1), hBL, mul_one]
  rw [map_pow, hf_eq, ← map_pow, ← map_mul]
  exact ofPS_coeff_neg _ (by omega)

/-- **Power Global Residue Theorem (Case ω)**:
For a decomposed tiny principal function `f_func = toFuncField A / toFuncField B`,
every `r : ℕ` and `i : Fin 3`, `∑ Q : Disk11, Ann7.res0 (fQ Q ^ r * ofPS (ω_i Q)) = 0`. -/
theorem grt_pow_omega {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7])
    (d : ℕ) (A B : Stage2.V d ℤ_[7])
    (hA_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A ≠ 0)
    (hB_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B ≠ 0)
    (uA uB : Disk11 → PowerSeries ℤ_[7])
    (huB : ∀ Q : Disk11, PadicInt.toZMod (PowerSeries.constantCoeff (uB Q)) ≠ 0)
    (hA_fac : ∀ Q : Disk11,
      evalV_PS d A Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uA Q)
    (hB_fac : ∀ Q : Disk11,
      evalV_PS d B Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uB Q)
    (hf_div : Stage2.divFuncRaw (Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
        Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne) =
      ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) -
                Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ)))
    (r : ℕ) (i : Fin 3) :
    let fQ : Disk11 → Ann7 := fun Q =>
      let IQ := I.filter (fun k => Q_d k = Q)
      let uBInv := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).unit⁻¹.1
      (∏ k ∈ IQ, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))) * Ann7.ofPS (uA Q * uBInv)
    ∑ Q : Disk11, Ann7.res0 (fQ Q ^ r * Ann7.ofPS ((diskSpec Q).omegaPullPS i)) = 0 := by
  intro fQ
  let fUnit : (Stage2.QfFuncField ℚ_[7])ˣ :=
    Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
    Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne
  let f_func : Stage2.QfFuncField ℚ_[7] := fUnit.val
  have hf_val : f_func =
      Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) /
      Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) := rfl
  let yPt : Disk11 × ℤ_[7] → ℚ_[7] := fun p =>
    ((evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).yPS : ℤ_[7]) : ℚ_[7]) /
    ((evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS : ℤ_[7]) : ℚ_[7])
  let T_all : Finset (Disk11 × ℤ_[7]) := I.image (fun k => (Q_d k, m₀ k))
  let T_fin : Finset (Disk11 × ℤ_[7]) :=
    T_all.filter (fun p => evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS ≠ 0)
  let S_y : Finset ℚ_[7] := T_fin.image yPt
  have hS_y : ∀ k ∈ I, evalPS (7 * m₀ k) (dvd_mul_right 7 (m₀ k)) (diskSpec (Q_d k)).zPS ≠ 0 →
      yPt (Q_d k, m₀ k) ∈ S_y := fun k hk hz =>
    Finset.mem_image_of_mem yPt (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hk, hz⟩)
  obtain ⟨af, haf⟩ := exists_denom_fin_mul_mem_affRing I Q_d m₁ m₀ fUnit hf_div S_y hS_y
  let D_fin : Polynomial ℚ_[7] := ∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ I.card
  let ωAff : Stage2.QfAffRing ℚ_[7] := match i with
    | 0 => Stage2.affX ℚ_[7]
    | 1 => Stage2.affY ℚ_[7]
    | 2 => 1
  have hω_eq : omegaRatioFunc i = algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) ωAff := by
    fin_cases i <;> simp [omegaRatioFunc, ωAff]
  let H : Stage2.QfFuncField ℚ_[7] := f_func ^ r * omegaRatioFunc i
  have hDr_eq : D_fin ^ r = ∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ (I.card * r) := by
    dsimp only [D_fin]; rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ => (pow_mul _ _ _).symm
  have hH_int : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ (I.card * r))) * H =
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (af ^ r * ωAff) := by
    dsimp only [H]
    rw [← hDr_eq, map_pow, map_pow, map_mul, map_pow, hω_eq, ← mul_assoc, ← mul_pow, haf]
  -- Apply `ratFunc_global_residue_zero` to `R := Tr(H / Q_X)`!
  let R : RatFunc ℚ_[7] := Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (H / Stage2.Q_X_func ℚ_[7])
  have hR_den : ∃ P : Polynomial ℚ_[7],
      R = algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P /
          (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (qInfY ^ 0) *
           ∏ y0 ∈ S_y, algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) ((Polynomial.X - Polynomial.C y0) ^ (I.card * r))) := by
    let D_r : Polynomial ℚ_[7] := ∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ (I.card * r)
    have hD_ne : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_r ≠ 0 := fun h0 =>
      (Finset.prod_ne_zero_iff.mpr fun y0 _ => pow_ne_zero _ (Polynomial.monic_X_sub_C y0).ne_zero)
        ((IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) (h0.trans (map_zero _).symm))
    have htr_D : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_r * R =
        Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
          (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (af ^ r * ωAff) / Stage2.Q_X_func ℚ_[7]) := by
      rw [← smul_eq_mul, ← LinearMap.map_smul, ← smul_div_assoc, Algebra.smul_def]
      change Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        ((AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_r) * H) /
          Stage2.Q_X_func ℚ_[7]) = _
      rw [← Stage2.affToFuncField_of ℚ_[7] D_r]
      change Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        ((algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
          (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) D_r) * H) / Stage2.Q_X_func ℚ_[7]) = _
      rw [hH_int]
    obtain ⟨P, hP⟩ := Stage2.trace_div_Q_X_mem_poly (af ^ r * ωAff)
    rw [← hP] at htr_D
    refine ⟨P, ?_⟩
    rw [pow_zero, map_one, one_mul, ← map_prod]
    apply eq_div_of_mul_eq hD_ne; rw [mul_comm]; exact htr_D
  have hGRT := ratFunc_global_residue_zero S_y 0 (I.card * r) R hR_den
  -- Term 1: `(ratFuncToLaurent R).coeff 1 = ∑ p : InfPlace, (ptLaurentEmb (infPlaceToDisk p) 0 (f_func^r) * ω_i).coeff (-1)`!
  have hTerm1 : (Stage2.ratFuncToLaurent ℚ_[7] R).coeff 1 =
      ∑ p : Stage2.InfPlace,
        (ptLaurentEmb (infPlaceToDisk p) 0 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).omegaPullPS i)))).coeff (-1) := by
    change Stage2.resFunc ℚ_[7] H = _
    rw [Stage2.resFunc_eq_sum_inf]
    have hsum3 : (∑ p : Stage2.InfPlace,
          (ptLaurentEmb (infPlaceToDisk p) 0 (f_func ^ r) *
            HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).omegaPullPS i)))).coeff (-1)) =
        (ptLaurentEmb (infPlaceToDisk .P0) 0 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk .P0)).omegaPullPS i)))).coeff (-1) +
        (ptLaurentEmb (infPlaceToDisk .P1) 0 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk .P1)).omegaPullPS i)))).coeff (-1) +
        (ptLaurentEmb (infPlaceToDisk .P2) 0 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk .P2)).omegaPullPS i)))).coeff (-1) := by
      have huniv : (Finset.univ : Finset Stage2.InfPlace) = {.P0, .P1, .P2} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    rw [hsum3]
    have heq_p : ∀ p : Stage2.InfPlace,
        (Stage2.infEmb ℚ_[7] p (H / Stage2.Q_X_func ℚ_[7])).coeff 1 =
        (ptLaurentEmb (infPlaceToDisk p) 0 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).omegaPullPS i)))).coeff (-1) := fun p => by
      rw [← ptLaurentEmb_inf_res_eq_infEmb p H, show H = f_func ^ r * omegaRatioFunc i from rfl,
        map_mul, mul_assoc, ← shiftPS_zero ((diskSpec (infPlaceToDisk p)).omegaPullPS 2),
        ← ptLaurentEmb_omegaPull_eq (infPlaceToDisk p) 0 i]
    rw [heq_p .P0, heq_p .P1, heq_p .P2]
  -- Term 2: `0` by `infL1_res_trace_omega`!
  have hTerm2 : AInfQ7.trace ((ratFuncExpandQInf R).coeff (-1)) = 0 := by
    rw [infL1_res_trace_omega S_y (I.card * r) H ⟨af ^ r * ωAff, hH_int⟩, AInfQ7.trace_zero]
  -- Term 3: `-∑ y0 ∈ S_y, ... = +∑ p ∈ T_fin, ...` by `finite_fiber_res_match`!
  have hTerm3 : -∑ y0 ∈ S_y, (ratFuncExpandAt y0 R).coeff (-1) =
      ∑ p ∈ T_fin,
        (ptLaurentEmb p.1 p.2 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).omegaPullPS i)))).coeff (-1) := by
    rw [← Finset.sum_neg_distrib]
    have hfib : ∑ y0 ∈ S_y, -(ratFuncExpandAt y0 R).coeff (-1) =
        ∑ y0 ∈ S_y, ∑ p ∈ T_fin.filter (fun p => yPt p = y0),
          (ptLaurentEmb p.1 p.2 (f_func ^ r) *
            HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).omegaPullPS i)))).coeff (-1) := by
      refine Finset.sum_congr rfl fun y0 hy0 => ?_
      let T_y0 := T_fin.filter (fun p => yPt p = y0)
      have hTy0_ne : T_y0.Nonempty := by
        rcases Finset.mem_image.mp hy0 with ⟨p, hp, rfl⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have hmatch := finite_fiber_res_match y0 T_y0 hTy0_ne
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
        (fun p hp => (Finset.mem_filter.mp hp).2) H (fun w hw_Y hw_not hH0 => ?_)
      · rw [hmatch, neg_neg]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [show H = f_func ^ r * omegaRatioFunc i from rfl, map_mul, mul_assoc,
          ← ptLaurentEmb_omegaPull_eq p.1 p.2 i]
      · -- Show `0 ≤ ordAt (Place.fin w) (Units.mk0 H hH0)`!
        have hω0 : omegaRatioFunc i ≠ 0 := fun hz => hH0 (by simp [H, hz])
        have hω_aff_ne : ωAff ≠ 0 := fun hz => hω0 (by rw [hω_eq, hz, map_zero])
        have hω_nn : 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (omegaRatioFunc i) hω0) := by
          have hu : Units.mk0 (omegaRatioFunc i) hω0 =
              Units.mk0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) ωAff) (by rwa [← hω_eq]) := by
            ext; exact hω_eq
          rw [hu, Stage2.ordAt_fin_algebraMap w hω_aff_ne]; exact Nat.cast_nonneg _
        have hH_u : Units.mk0 H hH0 = fUnit ^ r * Units.mk0 (omegaRatioFunc i) hω0 := by ext; rfl
        rw [hH_u, Stage2.ordAt_mul, Stage2.ordAt_pow]
        have hf_nn : 0 ≤ Stage2.ordAt (Stage2.Place.fin w) fUnit := by
          have h1 := congrFun (congrArg DFunLike.coe hf_div) (Stage2.Place.fin w)
          have hsum_app : ∀ (s : Finset ι) (F : ι → Stage2.Div ℚ_[7]) (u : Stage2.Place ℚ_[7]),
              (∑ x ∈ s, F x) u = ∑ x ∈ s, F x u := fun s F u => by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons x s hx ihs => simp
          rw [Stage2.divFuncRaw_apply, hsum_app] at h1
          rw [h1]
          refine Finset.sum_nonneg fun k hk => ?_
          rw [Finsupp.sub_apply]
          have hne0 : Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k)) ≠ Stage2.Place.fin w := by
            intro heq
            have hz0 : evalPS (7 * m₀ k) (dvd_mul_right 7 (m₀ k)) (diskSpec (Q_d k)).zPS ≠ 0 := by
              intro hz
              rcases (evalPS_zPS_eq_zero_iff (Q_d k) (m₀ k)).mp hz with ⟨p, hQ, hm⟩
              rw [hQ, hm, ptPlace_diskParamPt_inf] at heq; cases heq
            obtain ⟨_, _, hQk, _, _, _, _, _, _, _, _, _, hplk⟩ := disk_aff_ps_spec (Q_d k) (m₀ k) hz0
            rw [hplk] at heq
            have hwk : w = Stage2.affPtSpectrum _ (yPt (Q_d k, m₀ k)) hQk := by cases heq; rfl
            have hyk : yPt (Q_d k, m₀ k) = y0 := by
              rw [hwk] at hw_Y
              change Stage2.evAffPt _ (yPt (Q_d k, m₀ k)) hQk
                (Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0) = 0 at hw_Y
              rw [map_sub, Stage2.evAffPt_affY, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
                sub_eq_zero] at hw_Y
              exact hw_Y
            exact hw_not (Q_d k, m₀ k) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hk, hz0⟩, hyk⟩)
              (by rw [hplk]; exact heq.symm)
          rw [Finsupp.single_eq_of_ne hne0.symm, sub_zero]
          by_cases h1p : Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k)) = Stage2.Place.fin w <;> simp [h1p]
        nlinarith
    rw [hfib, Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem yPt hp)]
  -- Combine `hTerm1`, `hTerm2`, `hTerm3` into `∑ Q : Disk11, Ann7.res0 (fQ Q ^ r * ofPS (ω_i Q)) = 0`!
  have hsum_ann : ∑ Q : Disk11, Ann7.res0 (fQ Q ^ r * Ann7.ofPS ((diskSpec Q).omegaPullPS i)) =
      ∑ p ∈ T_all,
        (ptLaurentEmb p.1 p.2 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).omegaPullPS i)))).coeff (-1) := by
    have hQ : ∀ Q : Disk11,
        Ann7.res0 (fQ Q ^ r * Ann7.ofPS ((diskSpec Q).omegaPullPS i)) =
        ∑ m ∈ (I.filter (fun k => Q_d k = Q)).image m₀,
          (ptLaurentEmb Q m (f_func ^ r) *
            HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS i)))).coeff (-1) := fun Q =>
      Ann7.res0_fQ_pow_mul_ofPS I Q_d m₁ m₀ d A B Q (uA Q) (uB Q) (huB Q) (hA_fac Q) (hB_fac Q) r ((diskSpec Q).omegaPullPS i)
    simp_rw [hQ]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun Q _ => ?_
    refine Finset.sum_bij (fun m _ => (Q, m))
      (fun m hm => by
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        rcases Finset.mem_filter.mp hk with ⟨hkI, hkQ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, hkI, by rw [hkQ]⟩, rfl⟩)
      (fun _ _ _ _ h => congrArg Prod.snd h)
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpT, hpQ⟩
        rcases Finset.mem_image.mp hpT with ⟨k, hkI, rfl⟩
        dsimp only at hpQ
        exact ⟨m₀ k, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkI, hpQ⟩, rfl⟩, by rw [hpQ]⟩)
      (fun _ _ => rfl)
  -- Split `T_all = T_fin ∪ T_inf` where `T_inf = T_all.filter (z = 0)`!
  let T_inf : Finset (Disk11 × ℤ_[7]) :=
    T_all.filter (fun p => ¬ evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS ≠ 0)
  have hT_split : ∑ p ∈ T_all,
        (ptLaurentEmb p.1 p.2 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).omegaPullPS i)))).coeff (-1) =
      (∑ p ∈ T_fin,
        (ptLaurentEmb p.1 p.2 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).omegaPullPS i)))).coeff (-1)) +
      (∑ p ∈ T_inf,
        (ptLaurentEmb p.1 p.2 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).omegaPullPS i)))).coeff (-1)) :=
    (Finset.sum_filter_add_sum_filter_not T_all _ _).symm
  have hT_inf_eq : ∑ p ∈ T_inf,
        (ptLaurentEmb p.1 p.2 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).omegaPullPS i)))).coeff (-1) =
      ∑ p : Stage2.InfPlace,
        (ptLaurentEmb (infPlaceToDisk p) 0 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).omegaPullPS i)))).coeff (-1) := by
    let S_inf : Finset Stage2.InfPlace := Finset.univ.filter (fun p => (infPlaceToDisk p, (0 : ℤ_[7])) ∈ T_all)
    have hbij : ∑ p ∈ T_inf,
          (ptLaurentEmb p.1 p.2 (f_func ^ r) *
            HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).omegaPullPS i)))).coeff (-1) =
        ∑ p ∈ S_inf,
          (ptLaurentEmb (infPlaceToDisk p) 0 (f_func ^ r) *
            HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).omegaPullPS i)))).coeff (-1) := by
      symm
      refine Finset.sum_bij (fun p _ => (infPlaceToDisk p, (0 : ℤ_[7])))
        (fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2,
          not_not.mpr ((evalPS_zPS_eq_zero_iff (infPlaceToDisk p) 0).mpr ⟨p, rfl, rfl⟩)⟩)
        (fun p1 _ p2 _ h => by
          have h1 : infPlaceToDisk p1 = infPlaceToDisk p2 := congrArg Prod.fst h
          cases p1 <;> cases p2 <;> simp [infPlaceToDisk] at h1 ⊢)
        (fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hqT, hqz⟩
          rcases (evalPS_zPS_eq_zero_iff q.1 q.2).mp (not_not.mp hqz) with ⟨p, hQ, hm⟩
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by rwa [← hQ, ← hm]⟩, Prod.ext hQ.symm hm.symm⟩)
        (fun _ _ => rfl)
    rw [hbij]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp_not => ?_
    have h0_not : (0 : ℤ_[7]) ∉ (I.filter (fun k => Q_d k = infPlaceToDisk p)).image m₀ := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hmk⟩
      rcases Finset.mem_filter.mp hk with ⟨hkI, hkQ⟩
      exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
        Finset.mem_image.mpr ⟨k, hkI, Prod.ext hkQ hmk⟩⟩)
    exact ptLaurentEmb_nonpole_res_zero I Q_d m₁ m₀ d A B (infPlaceToDisk p)
      (uA (infPlaceToDisk p)) (uB (infPlaceToDisk p)) (huB (infPlaceToDisk p))
      (hA_fac (infPlaceToDisk p)) (hB_fac (infPlaceToDisk p)) 0 h0_not r
      ((diskSpec (infPlaceToDisk p)).omegaPullPS i)
  rw [hsum_ann, hT_split, hT_inf_eq, ← hTerm1, ← hTerm3]
  linear_combination hGRT + hTerm2

/-- **Power Global Residue Theorem (Case η)**:
For a decomposed tiny principal function `f_func = toFuncField A / toFuncField B`,
every `r : ℕ` and `j : Fin 3`,
`resInfM3 (fInf.coeQ7 ^ r) j + ∑ Q : Disk11, Ann7.res0 (fQ Q ^ r * ofPS (η_j Q)) = 0`. -/
theorem grt_pow_eta {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7])
    (d : ℕ) (A B : Stage2.V d ℤ_[7])
    (hA_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A ≠ 0)
    (hB_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B ≠ 0)
    (hB_inf : toAInfF7 (evalV_Ser5Z7 d B).s0 ≠ ⟨0, 0, 0, 0⟩)
    (uA uB : Disk11 → PowerSeries ℤ_[7])
    (huB : ∀ Q : Disk11, PadicInt.toZMod (PowerSeries.constantCoeff (uB Q)) ≠ 0)
    (hA_fac : ∀ Q : Disk11,
      evalV_PS d A Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uA Q)
    (hB_fac : ∀ Q : Disk11,
      evalV_PS d B Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uB Q)
    (hf_div : Stage2.divFuncRaw (Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
        Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne) =
      ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) -
                Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ)))
    (r : ℕ) (j : Fin 3) :
    let fInf : Ser5Z7 := evalV_Ser5Z7 d A * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf
    let fQ : Disk11 → Ann7 := fun Q =>
      let IQ := I.filter (fun k => Q_d k = Q)
      let uBInv := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).unit⁻¹.1
      (∏ k ∈ IQ, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))) * Ann7.ofPS (uA Q * uBInv)
    resInfM3 (fInf.coeQ7 ^ r) j +
      ∑ Q : Disk11, Ann7.res0 (fQ Q ^ r * Ann7.ofPS ((diskSpec Q).etaPullPS j)) = 0 := by
  intro fInf fQ
  let fUnit : (Stage2.QfFuncField ℚ_[7])ˣ :=
    Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
    Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne
  let f_func : Stage2.QfFuncField ℚ_[7] := fUnit.val
  let yPt : Disk11 × ℤ_[7] → ℚ_[7] := fun p =>
    ((evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).yPS : ℤ_[7]) : ℚ_[7]) /
    ((evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS : ℤ_[7]) : ℚ_[7])
  let T_all : Finset (Disk11 × ℤ_[7]) := I.image (fun k => (Q_d k, m₀ k))
  let T_fin : Finset (Disk11 × ℤ_[7]) :=
    T_all.filter (fun p => evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS ≠ 0)
  let S_y : Finset ℚ_[7] := T_fin.image yPt
  have hS_y : ∀ k ∈ I, evalPS (7 * m₀ k) (dvd_mul_right 7 (m₀ k)) (diskSpec (Q_d k)).zPS ≠ 0 →
      yPt (Q_d k, m₀ k) ∈ S_y := fun k hk hz =>
    Finset.mem_image_of_mem yPt (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hk, hz⟩)
  obtain ⟨af, haf⟩ := exists_denom_fin_mul_mem_affRing I Q_d m₁ m₀ fUnit hf_div S_y hS_y
  let D_fin : Polynomial ℚ_[7] := ∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ I.card
  let H : Stage2.QfFuncField ℚ_[7] := f_func ^ r * etaRatioFunc j
  let R : RatFunc ℚ_[7] := Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (H / Stage2.Q_X_func ℚ_[7])
  -- Denominator `qInfY ^ 3 * D_fin ^ r` clears `H` into `QfAffRing ℚ_[7]`!
  let cof : Stage2.QfAffRing ℚ_[7] :=
    -((Stage2.affX ℚ_[7]) ^ 2 - Stage2.affX ℚ_[7] * (Stage2.affY ℚ_[7]) ^ 2 -
      Stage2.affX ℚ_[7] * Stage2.affY ℚ_[7] - 4 * Stage2.affX ℚ_[7] +
      2 * (Stage2.affY ℚ_[7]) ^ 3 + 2 * (Stage2.affY ℚ_[7]) ^ 2 +
      7 * Stage2.affY ℚ_[7] + 5)
  have hqInf_aff : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) qInfY =
      (Stage2.affX ℚ_[7] + Stage2.affY ℚ_[7] + 1) * cof := by
    rw [qInfY_in_affRing_eq]; dsimp only [cof]; ring
  have hL1_ff_ne : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (Stage2.affX ℚ_[7] + Stage2.affY ℚ_[7] + 1) ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])) hqInf_aff
    rw [map_mul, h0, zero_mul] at h1
    have h2 : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) qInfY = 0 :=
      (IsFractionRing.injective (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])) (h1.trans (map_zero _).symm)
    have h3 : Stage2.affToFuncField ℚ_[7] (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) qInfY) = 0 := by
      rw [h2, map_zero]
    rw [Stage2.affToFuncField_of] at h3
    exact qInfY_ne_zero ((IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7]))
      ((RingHom.injective (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]))) (h3.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  let pEtaAff : Stage2.QfAffRing ℚ_[7] := pEtaNum j (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7]) 1
  let hAff : Stage2.QfAffRing ℚ_[7] :=
    algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) ((etaDen : ℚ_[7])⁻¹) * af ^ r * pEtaAff * cof ^ 3
  have hDr_eq : D_fin ^ r = ∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ (I.card * r) := by
    dsimp only [D_fin]; rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ => (pow_mul _ _ _).symm
  have hH_clear : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (qInfY ^ 3 * ∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ (I.card * r))) * H =
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) hAff := by
    rw [← hDr_eq, map_mul, map_pow, map_pow, hqInf_aff, map_mul, map_pow, map_pow, map_mul, mul_pow]
    dsimp only [H, etaRatioFunc, hAff, pEtaAff]
    have hfr : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
          (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) D_fin) ^ r * f_func ^ r =
        algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (af ^ r) := by
      rw [← mul_pow, haf, map_pow]
    have hden_ne : algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (etaDen : ℚ_[7]) ≠ 0 := by
      intro h0
      exact (by norm_num [etaDen] : (etaDen : ℚ_[7]) ≠ 0)
        ((algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7])).injective (h0.trans (map_zero _).symm))
    have hden_inv : algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) ((etaDen : ℚ_[7])⁻¹) *
        algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (etaDen : ℚ_[7]) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (by norm_num [etaDen]), map_one]
    have hL1_eq : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
          (Stage2.affX ℚ_[7] + Stage2.affY ℚ_[7] + 1) =
        algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]) +
        algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]) + 1 := by
      simp only [map_add, map_one]
    have hp_eq : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
          (pEtaNum j (Stage2.affX ℚ_[7]) (Stage2.affY ℚ_[7]) 1) =
        pEtaNum j (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]))
                  (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) 1 := by
      rw [map_pEtaNum, map_one]
    rw [map_mul, map_mul, map_mul, map_pow, hp_eq,
      ← IsScalarTower.algebraMap_apply ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])]
    set L1 := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (Stage2.affX ℚ_[7] + Stage2.affY ℚ_[7] + 1)
    set P_eta := pEtaNum j
      (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]))
      (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) 1
    rw [← hL1_eq]
    have hclear_alg : ∀ {K : Type} [Field K] (L1 cof D f af P_eta den iden : K),
        den ≠ 0 → L1 ≠ 0 → iden * den = 1 → D * f = af →
        (L1 ^ 3 * cof ^ 3) * D * (f * (P_eta / (den * L1 ^ 3))) = iden * af * P_eta * cof ^ 3 := by
      intro K _ L1 cof D f af P_eta den iden hden hL hinv hfr'
      have hL3' : L1 ^ 3 ≠ 0 := pow_ne_zero 3 hL
      rw [← hfr']; field_simp [hden, hL3']
      linear_combination -(cof ^ 3 * D * f * P_eta) * hinv
    rw [map_pow]
    exact hclear_alg (K := Stage2.QfFuncField ℚ_[7]) L1
      (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) cof)
      (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) D_fin) ^ r)
      (f_func ^ r) (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) af ^ r)
      P_eta (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (etaDen : ℚ_[7]))
      (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) ((etaDen : ℚ_[7])⁻¹))
      hden_ne hL1_ff_ne hden_inv (by rw [hfr, map_pow])
  have hR_den : ∃ P : Polynomial ℚ_[7],
      R = algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) P /
          (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (qInfY ^ 3) *
           ∏ y0 ∈ S_y, algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) ((Polynomial.X - Polynomial.C y0) ^ (I.card * r))) := by
    let D_all : Polynomial ℚ_[7] := qInfY ^ 3 * ∏ y0 ∈ S_y, (Polynomial.X - Polynomial.C y0) ^ (I.card * r)
    have hD_ne : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_all ≠ 0 := fun h0 =>
      (mul_ne_zero (pow_ne_zero 3 qInfY_ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun y0 _ => pow_ne_zero _ (Polynomial.monic_X_sub_C y0).ne_zero))
        ((IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7])) (h0.trans (map_zero _).symm))
    have htr_D : algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_all * R =
        Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
          (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) hAff / Stage2.Q_X_func ℚ_[7]) := by
      rw [← smul_eq_mul, ← LinearMap.map_smul, ← smul_div_assoc, Algebra.smul_def]
      change Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        ((AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) D_all) * H) /
          Stage2.Q_X_func ℚ_[7]) = _
      rw [← Stage2.affToFuncField_of ℚ_[7] D_all]
      change Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        ((algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
          (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) D_all) * H) / Stage2.Q_X_func ℚ_[7]) = _
      rw [hH_clear]
    obtain ⟨P, hP⟩ := Stage2.trace_div_Q_X_mem_poly hAff
    rw [← hP] at htr_D
    refine ⟨P, ?_⟩
    rw [← map_prod, ← map_mul]
    apply eq_div_of_mul_eq hD_ne; rw [mul_comm]; exact htr_D
  have hGRT := ratFunc_global_residue_zero S_y 3 (I.card * r) R hR_den
  -- Term 1: `(ratFuncToLaurent R).coeff 1 = ∑ p : InfPlace, (ptLaurentEmb (infPlaceToDisk p) 0 (f_func^r) * η_j).coeff (-1)`!
  have hTerm1 : (Stage2.ratFuncToLaurent ℚ_[7] R).coeff 1 =
      ∑ p : Stage2.InfPlace,
        (ptLaurentEmb (infPlaceToDisk p) 0 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).etaPullPS j)))).coeff (-1) := by
    change Stage2.resFunc ℚ_[7] H = _
    rw [Stage2.resFunc_eq_sum_inf]
    have hsum3 : (∑ p : Stage2.InfPlace,
          (ptLaurentEmb (infPlaceToDisk p) 0 (f_func ^ r) *
            HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).etaPullPS j)))).coeff (-1)) =
        (ptLaurentEmb (infPlaceToDisk .P0) 0 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk .P0)).etaPullPS j)))).coeff (-1) +
        (ptLaurentEmb (infPlaceToDisk .P1) 0 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk .P1)).etaPullPS j)))).coeff (-1) +
        (ptLaurentEmb (infPlaceToDisk .P2) 0 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk .P2)).etaPullPS j)))).coeff (-1) := by
      have huniv : (Finset.univ : Finset Stage2.InfPlace) = {.P0, .P1, .P2} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    rw [hsum3]
    have heq_p : ∀ p : Stage2.InfPlace,
        (Stage2.infEmb ℚ_[7] p (H / Stage2.Q_X_func ℚ_[7])).coeff 1 =
        (ptLaurentEmb (infPlaceToDisk p) 0 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).etaPullPS j)))).coeff (-1) := fun p => by
      rw [← ptLaurentEmb_inf_res_eq_infEmb p H, show H = f_func ^ r * etaRatioFunc j from rfl,
        map_mul, mul_assoc, ← shiftPS_zero ((diskSpec (infPlaceToDisk p)).omegaPullPS 2),
        ← ptLaurentEmb_etaPull_eq (infPlaceToDisk p) 0 j]
    rw [heq_p .P0, heq_p .P1, heq_p .P2]
  -- Term 2: `-AInfQ7.trace ((ratFuncExpandQInf R).coeff (-1)) = resInfM3 (fInf.coeQ7 ^ r) j`!
  have hTerm2 : -AInfQ7.trace ((ratFuncExpandQInf R).coeff (-1)) = resInfM3 (fInf.coeQ7 ^ r) j :=
    infL1_res_trace_eta d A B hB_inf S_y I.card ⟨af, haf⟩ r j
  -- Term 3: `-∑ y0 ∈ S_y, ... = +∑ p ∈ T_fin, ...` by `finite_fiber_res_match`!
  have hTerm3 : -∑ y0 ∈ S_y, (ratFuncExpandAt y0 R).coeff (-1) =
      ∑ p ∈ T_fin,
        (ptLaurentEmb p.1 p.2 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).etaPullPS j)))).coeff (-1) := by
    rw [← Finset.sum_neg_distrib]
    have hfib : ∑ y0 ∈ S_y, -(ratFuncExpandAt y0 R).coeff (-1) =
        ∑ y0 ∈ S_y, ∑ p ∈ T_fin.filter (fun p => yPt p = y0),
          (ptLaurentEmb p.1 p.2 (f_func ^ r) *
            HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).etaPullPS j)))).coeff (-1) := by
      refine Finset.sum_congr rfl fun y0 hy0 => ?_
      let T_y0 := T_fin.filter (fun p => yPt p = y0)
      have hTy0_ne : T_y0.Nonempty := by
        rcases Finset.mem_image.mp hy0 with ⟨p, hp, rfl⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have hmatch := finite_fiber_res_match y0 T_y0 hTy0_ne
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
        (fun p hp => (Finset.mem_filter.mp hp).2) H (fun w hw_Y hw_not hH0 => ?_)
      · rw [hmatch, neg_neg]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [show H = f_func ^ r * etaRatioFunc j from rfl, map_mul, mul_assoc,
          ← ptLaurentEmb_etaPull_eq p.1 p.2 j]
      · have heta0 : etaRatioFunc j ≠ 0 := fun hz => hH0 (by simp [H, hz])
        have heta_nn := ordAt_etaRatioFunc_nonneg_of_fin_over_Q7 w y0 hw_Y j heta0
        have hH_u : Units.mk0 H hH0 = fUnit ^ r * Units.mk0 (etaRatioFunc j) heta0 := by ext; rfl
        rw [hH_u, Stage2.ordAt_mul, Stage2.ordAt_pow]
        have hf_nn : 0 ≤ Stage2.ordAt (Stage2.Place.fin w) fUnit := by
          have h1 := congrFun (congrArg DFunLike.coe hf_div) (Stage2.Place.fin w)
          have hsum_app : ∀ (s : Finset ι) (F : ι → Stage2.Div ℚ_[7]) (u : Stage2.Place ℚ_[7]),
              (∑ x ∈ s, F x) u = ∑ x ∈ s, F x u := fun s F u => by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons x s hx ihs => simp
          rw [Stage2.divFuncRaw_apply, hsum_app] at h1
          rw [h1]
          refine Finset.sum_nonneg fun k hk => ?_
          rw [Finsupp.sub_apply]
          have hne0 : Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k)) ≠ Stage2.Place.fin w := by
            intro heq
            have hz0 : evalPS (7 * m₀ k) (dvd_mul_right 7 (m₀ k)) (diskSpec (Q_d k)).zPS ≠ 0 := by
              intro hz
              rcases (evalPS_zPS_eq_zero_iff (Q_d k) (m₀ k)).mp hz with ⟨p, hQ, hm⟩
              rw [hQ, hm, ptPlace_diskParamPt_inf] at heq; cases heq
            obtain ⟨_, _, hQk, _, _, _, _, _, _, _, _, _, hplk⟩ := disk_aff_ps_spec (Q_d k) (m₀ k) hz0
            rw [hplk] at heq
            have hwk : w = Stage2.affPtSpectrum _ (yPt (Q_d k, m₀ k)) hQk := by cases heq; rfl
            have hyk : yPt (Q_d k, m₀ k) = y0 := by
              rw [hwk] at hw_Y
              change Stage2.evAffPt _ (yPt (Q_d k, m₀ k)) hQk
                (Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0) = 0 at hw_Y
              rw [map_sub, Stage2.evAffPt_affY, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
                sub_eq_zero] at hw_Y
              exact hw_Y
            exact hw_not (Q_d k, m₀ k) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hk, hz0⟩, hyk⟩)
              (by rw [hplk]; exact heq.symm)
          rw [Finsupp.single_eq_of_ne hne0.symm, sub_zero]
          by_cases h1p : Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k)) = Stage2.Place.fin w <;> simp [h1p]
        nlinarith
    rw [hfib, Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem yPt hp)]
  -- Combine into `resInfM3 (fInf.coeQ7 ^ r) j + ∑ Q : Disk11, Ann7.res0 (fQ Q ^ r * ofPS (η_j Q)) = 0`!
  have hsum_ann : ∑ Q : Disk11, Ann7.res0 (fQ Q ^ r * Ann7.ofPS ((diskSpec Q).etaPullPS j)) =
      ∑ p ∈ T_all,
        (ptLaurentEmb p.1 p.2 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).etaPullPS j)))).coeff (-1) := by
    have hQ : ∀ Q : Disk11,
        Ann7.res0 (fQ Q ^ r * Ann7.ofPS ((diskSpec Q).etaPullPS j)) =
        ∑ m ∈ (I.filter (fun k => Q_d k = Q)).image m₀,
          (ptLaurentEmb Q m (f_func ^ r) *
            HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).etaPullPS j)))).coeff (-1) := fun Q =>
      Ann7.res0_fQ_pow_mul_ofPS I Q_d m₁ m₀ d A B Q (uA Q) (uB Q) (huB Q) (hA_fac Q) (hB_fac Q) r ((diskSpec Q).etaPullPS j)
    simp_rw [hQ]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun Q _ => ?_
    refine Finset.sum_bij (fun m _ => (Q, m))
      (fun m hm => by
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        rcases Finset.mem_filter.mp hk with ⟨hkI, hkQ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, hkI, by rw [hkQ]⟩, rfl⟩)
      (fun _ _ _ _ h => congrArg Prod.snd h)
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpT, hpQ⟩
        rcases Finset.mem_image.mp hpT with ⟨k, hkI, rfl⟩
        dsimp only at hpQ
        exact ⟨m₀ k, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkI, hpQ⟩, rfl⟩, by rw [hpQ]⟩)
      (fun _ _ => rfl)
  let T_inf : Finset (Disk11 × ℤ_[7]) :=
    T_all.filter (fun p => ¬ evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS ≠ 0)
  have hT_split : ∑ p ∈ T_all,
        (ptLaurentEmb p.1 p.2 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).etaPullPS j)))).coeff (-1) =
      (∑ p ∈ T_fin,
        (ptLaurentEmb p.1 p.2 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).etaPullPS j)))).coeff (-1)) +
      (∑ p ∈ T_inf,
        (ptLaurentEmb p.1 p.2 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).etaPullPS j)))).coeff (-1)) :=
    (Finset.sum_filter_add_sum_filter_not T_all _ _).symm
  have hT_inf_eq : ∑ p ∈ T_inf,
        (ptLaurentEmb p.1 p.2 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).etaPullPS j)))).coeff (-1) =
      ∑ p : Stage2.InfPlace,
        (ptLaurentEmb (infPlaceToDisk p) 0 (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).etaPullPS j)))).coeff (-1) := by
    let S_inf : Finset Stage2.InfPlace := Finset.univ.filter (fun p => (infPlaceToDisk p, (0 : ℤ_[7])) ∈ T_all)
    have hbij : ∑ p ∈ T_inf,
          (ptLaurentEmb p.1 p.2 (f_func ^ r) *
            HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).etaPullPS j)))).coeff (-1) =
        ∑ p ∈ S_inf,
          (ptLaurentEmb (infPlaceToDisk p) 0 (f_func ^ r) *
            HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).etaPullPS j)))).coeff (-1) := by
      symm
      refine Finset.sum_bij (fun p _ => (infPlaceToDisk p, (0 : ℤ_[7])))
        (fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2,
          not_not.mpr ((evalPS_zPS_eq_zero_iff (infPlaceToDisk p) 0).mpr ⟨p, rfl, rfl⟩)⟩)
        (fun p1 _ p2 _ h => by
          have h1 : infPlaceToDisk p1 = infPlaceToDisk p2 := congrArg Prod.fst h
          cases p1 <;> cases p2 <;> simp [infPlaceToDisk] at h1 ⊢)
        (fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hqT, hqz⟩
          rcases (evalPS_zPS_eq_zero_iff q.1 q.2).mp (not_not.mp hqz) with ⟨p, hQ, hm⟩
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by rwa [← hQ, ← hm]⟩, Prod.ext hQ.symm hm.symm⟩)
        (fun _ _ => rfl)
    rw [hbij]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp_not => ?_
    have h0_not : (0 : ℤ_[7]) ∉ (I.filter (fun k => Q_d k = infPlaceToDisk p)).image m₀ := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hmk⟩
      rcases Finset.mem_filter.mp hk with ⟨hkI, hkQ⟩
      exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ p,
        Finset.mem_image.mpr ⟨k, hkI, Prod.ext hkQ hmk⟩⟩)
    exact ptLaurentEmb_nonpole_res_zero I Q_d m₁ m₀ d A B (infPlaceToDisk p)
      (uA (infPlaceToDisk p)) (uB (infPlaceToDisk p)) (huB (infPlaceToDisk p))
      (hA_fac (infPlaceToDisk p)) (hB_fac (infPlaceToDisk p)) 0 h0_not r
      ((diskSpec (infPlaceToDisk p)).etaPullPS j)
  rw [hsum_ann, hT_split, hT_inf_eq, ← hTerm1, ← hTerm2, ← hTerm3]
  linear_combination hGRT

/-! ### Polynomial Lift to `logTruncAnn` and `logTruncSer5Q7` -/

private noncomputable def ofQ7AnnHom : ℚ_[7] →+* Ann7 where
  toFun := Ann7.ofQ7
  map_one' := by apply Ann7.ext; funext n; simp [Ann7.ofQ7_coeff, Ann7.one_coeff]
  map_mul' a b := by
    apply Ann7.ext; funext n; simp only [Ann7.mul_coeff, Ann7.ofQ7_coeff]
    rw [tsum_eq_single (0 : ℤ)] <;> simp +contextual
  map_zero' := by apply Ann7.ext; funext n; simp [Ann7.ofQ7_coeff, Ann7.zero_coeff]
  map_add' a b := by apply Ann7.ext; funext n; simp only [Ann7.sum_coeff, Ann7.ofQ7_coeff]; split_ifs <;> simp

private noncomputable def ofQ7Ser5Hom : ℚ_[7] →+* Ser5Q7 where
  toFun := Ser5Q7.ofQ7
  map_one' := by apply Ser5Q7.ext <;> apply AInfQ7.ext <;> simp [Ser5Q7.ofQ7, Ser5Q7.ofAInf, AInfQ7.ofQ7]
  map_mul' a b := by
    apply Ser5Q7.ext <;> apply AInfQ7.ext <;>
      simp [Ser5Q7.ofQ7, Ser5Q7.ofAInf, AInfQ7.ofQ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
  map_zero' := by apply Ser5Q7.ext <;> apply AInfQ7.ext <;> simp [Ser5Q7.ofQ7, Ser5Q7.ofAInf, AInfQ7.ofQ7]
  map_add' a b := by apply Ser5Q7.ext <;> apply AInfQ7.ext <;> simp [Ser5Q7.ofQ7, Ser5Q7.ofAInf, AInfQ7.ofQ7]

private lemma resInfM3_add (G1 G2 : Ser5Q7) (j : Fin 3) :
    resInfM3 (G1 + G2) j = resInfM3 G1 j + resInfM3 G2 j := by
  unfold resInfM3; rw [add_mul, Ser5Q7.sum_s2, AInfQ7.trace_add]

private lemma resInfM3_ofQ7_mul (c : ℚ_[7]) (G : Ser5Q7) (j : Fin 3) :
    resInfM3 (Ser5Q7.ofQ7 c * G) j = c * resInfM3 G j := by
  have hsc : ∀ x : AInfQ7, AInfQ7.ofQ7 c * x = AInfQ7.scale c x := fun x => by
    apply AInfQ7.ext <;>
      simp [AInfQ7.ofQ7, AInfQ7.scale, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
  unfold resInfM3
  rw [mul_assoc, Ser5Q7.mul_s2]
  simp only [Ser5Q7.ofQ7, Ser5Q7.ofAInf, zero_mul, add_zero, hsc, AInfQ7.trace_scale]

private lemma resInfM3_zero (j : Fin 3) : resInfM3 0 j = 0 := by
  unfold resInfM3; rw [zero_mul]; exact AInfQ7.trace_zero

private noncomputable def logTruncPoly (N : ℕ) : Polynomial ℚ_[7] :=
  ∑ k ∈ Finset.range N,
    Polynomial.C ((-1 : ℚ_[7]) ^ k * (((k + 1 : ℕ) : ℚ_[7])⁻¹)) * (Polynomial.X - 1) ^ (k + 1)

private lemma eval2_logTruncPoly_ann (N : ℕ) (f : Ann7) :
    (logTruncPoly N).eval₂ ofQ7AnnHom f = Ann7.logTruncAnn N f := by
  change Polynomial.eval₂RingHom ofQ7AnnHom f (logTruncPoly N) = Ann7.logTruncAnn N f
  unfold logTruncPoly Ann7.logTruncAnn
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
    Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one]
  rfl

private lemma eval2_logTruncPoly_ser5 (N : ℕ) (F : Ser5Q7) :
    (logTruncPoly N).eval₂ ofQ7Ser5Hom F = logTruncSer5Q7 N F := by
  change Polynomial.eval₂RingHom ofQ7Ser5Hom F (logTruncPoly N) = logTruncSer5Q7 N F
  unfold logTruncPoly logTruncSer5Q7
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
    Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one]
  rfl

/-- **Truncated-Log Global Residue Theorem (Case ω)** for every `N : ℕ` and `i : Fin 3`. -/
theorem grt_logTrunc_omega {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7])
    (d : ℕ) (A B : Stage2.V d ℤ_[7])
    (hA_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A ≠ 0)
    (hB_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B ≠ 0)
    (uA uB : Disk11 → PowerSeries ℤ_[7])
    (huB : ∀ Q : Disk11, PadicInt.toZMod (PowerSeries.constantCoeff (uB Q)) ≠ 0)
    (hA_fac : ∀ Q : Disk11,
      evalV_PS d A Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uA Q)
    (hB_fac : ∀ Q : Disk11,
      evalV_PS d B Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uB Q)
    (hf_div : Stage2.divFuncRaw (Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
        Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne) =
      ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) -
                Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ)))
    (N : ℕ) (i : Fin 3) :
    let fQ : Disk11 → Ann7 := fun Q =>
      let IQ := I.filter (fun k => Q_d k = Q)
      let uBInv := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).unit⁻¹.1
      (∏ k ∈ IQ, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))) * Ann7.ofPS (uA Q * uBInv)
    ∑ Q : Disk11, Ann7.res0 (Ann7.logTruncAnn N (fQ Q) * Ann7.ofPS ((diskSpec Q).omegaPullPS i)) = 0 := by
  intro fQ
  have hpoly : ∀ P : Polynomial ℚ_[7],
      ∑ Q : Disk11, Ann7.res0 (P.eval₂ ofQ7AnnHom (fQ Q) * Ann7.ofPS ((diskSpec Q).omegaPullPS i)) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P1 P2 ih1 ih2 =>
      simp_rw [Polynomial.eval₂_add, add_mul, Ann7.res0_add, Finset.sum_add_distrib]
      rw [ih1, ih2, add_zero]
    | monomial r c =>
      simp_rw [Polynomial.eval₂_monomial]
      change ∑ Q : Disk11, Ann7.res0 ((Ann7.ofQ7 c * fQ Q ^ r) * Ann7.ofPS ((diskSpec Q).omegaPullPS i)) = 0
      simp_rw [mul_assoc, Ann7.res0_ofQ7_mul, ← Finset.mul_sum]
      rw [grt_pow_omega I Q_d m₁ m₀ d A B hA_ne hB_ne uA uB huB hA_fac hB_fac hf_div r i, mul_zero]
  simpa only [eval2_logTruncPoly_ann] using hpoly (logTruncPoly N)

/-- **Truncated-Log Global Residue Theorem (Case η)** for every `N : ℕ` and `j : Fin 3`. -/
theorem grt_logTrunc_eta {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7])
    (d : ℕ) (A B : Stage2.V d ℤ_[7])
    (hA_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A ≠ 0)
    (hB_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B ≠ 0)
    (hB_inf : toAInfF7 (evalV_Ser5Z7 d B).s0 ≠ ⟨0, 0, 0, 0⟩)
    (uA uB : Disk11 → PowerSeries ℤ_[7])
    (huB : ∀ Q : Disk11, PadicInt.toZMod (PowerSeries.constantCoeff (uB Q)) ≠ 0)
    (hA_fac : ∀ Q : Disk11,
      evalV_PS d A Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uA Q)
    (hB_fac : ∀ Q : Disk11,
      evalV_PS d B Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uB Q)
    (hf_div : Stage2.divFuncRaw (Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
        Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne) =
      ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) -
                Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ)))
    (N : ℕ) (j : Fin 3) :
    let fInf : Ser5Z7 := evalV_Ser5Z7 d A * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf
    let fQ : Disk11 → Ann7 := fun Q =>
      let IQ := I.filter (fun k => Q_d k = Q)
      let uBInv := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).unit⁻¹.1
      (∏ k ∈ IQ, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))) * Ann7.ofPS (uA Q * uBInv)
    resInfM3 (logTruncSer5Q7 N fInf.coeQ7) j +
      ∑ Q : Disk11, Ann7.res0 (Ann7.logTruncAnn N (fQ Q) * Ann7.ofPS ((diskSpec Q).etaPullPS j)) = 0 := by
  intro fInf fQ
  have hpoly : ∀ P : Polynomial ℚ_[7],
      resInfM3 (P.eval₂ ofQ7Ser5Hom fInf.coeQ7) j +
      ∑ Q : Disk11, Ann7.res0 (P.eval₂ ofQ7AnnHom (fQ Q) * Ann7.ofPS ((diskSpec Q).etaPullPS j)) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P1 P2 ih1 ih2 =>
      simp_rw [Polynomial.eval₂_add, resInfM3_add, add_mul, Ann7.res0_add, Finset.sum_add_distrib]
      linear_combination ih1 + ih2
    | monomial r c =>
      simp_rw [Polynomial.eval₂_monomial]
      change resInfM3 (Ser5Q7.ofQ7 c * fInf.coeQ7 ^ r) j +
        ∑ Q : Disk11, Ann7.res0 ((Ann7.ofQ7 c * fQ Q ^ r) * Ann7.ofPS ((diskSpec Q).etaPullPS j)) = 0
      simp_rw [resInfM3_ofQ7_mul, mul_assoc, Ann7.res0_ofQ7_mul, ← Finset.mul_sum, ← mul_add]
      rw [grt_pow_eta I Q_d m₁ m₀ d A B hA_ne hB_ne hB_inf uA uB huB hA_fac hB_fac hf_div r j, mul_zero]
  simpa only [eval2_logTruncPoly_ser5, eval2_logTruncPoly_ann] using hpoly (logTruncPoly N)

/-! ## Section 4: Multi-Pair Annulus Log Residue Theorem and Abel Theorem -/

private lemma Ann7.boundedBy_sub_one_mul {a b : Ann7}
    (ha : (a - 1).BoundedBy (Real.sqrt 7)⁻¹) (hb : (b - 1).BoundedBy (Real.sqrt 7)⁻¹) :
    (a * b - 1).BoundedBy (Real.sqrt 7)⁻¹ := by
  have hsplit : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by ring
  rw [hsplit]
  have hprod := Ann7.boundedBy_mul (by positivity) (by positivity) ha hb
  have hsq_le : (Real.sqrt 7)⁻¹ * (Real.sqrt 7)⁻¹ ≤ (Real.sqrt 7)⁻¹ := by
    have h1 : (Real.sqrt 7)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by norm_num)
    calc (Real.sqrt 7)⁻¹ * (Real.sqrt 7)⁻¹ ≤ (Real.sqrt 7)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.sqrt 7)⁻¹ := mul_one _
  have h12 := Ann7.boundedBy_add ha hb
  rw [max_self] at h12
  have h123 := Ann7.boundedBy_add h12 (fun n => (hprod n).trans hsq_le)
  rwa [max_self] at h123

private lemma Ann7.boundedBy_lin_inv_sub_one (m₁ m₀ : ℤ_[7]) :
    (Ann7.linSubSevenMul m₁ * Ann7.invSubSevenMul m₀ - 1).BoundedBy (Real.sqrt 7)⁻¹ := by
  have hrew : Ann7.linSubSevenMul m₁ * Ann7.invSubSevenMul m₀ - 1 =
      Ann7.ofQ7 ((7 * (m₀ - m₁) : ℤ_[7]) : ℚ_[7]) * Ann7.invSubSevenMul m₀ := by
    have hlin : Ann7.linSubSevenMul m₁ - Ann7.linSubSevenMul m₀ = Ann7.ofQ7 ((7 * (m₀ - m₁) : ℤ_[7]) : ℚ_[7]) := by
      apply Ann7.ext; funext n; simp only [Ann7.sub_coeff, Ann7.linSubSevenMul, Ann7.ofQ7_coeff]
      by_cases h1 : n = 1
      · subst h1; simp
      · by_cases h0 : n = 0
        · subst h0; simp [PadicInt.coe_mul, PadicInt.coe_sub, padicInt_coe_ofNat 7]; ring
        · simp [h1, h0]
    calc Ann7.linSubSevenMul m₁ * Ann7.invSubSevenMul m₀ - 1
        = (Ann7.linSubSevenMul m₁ - Ann7.linSubSevenMul m₀) * Ann7.invSubSevenMul m₀ := by
          rw [sub_mul, Ann7.linSubSevenMul_mul_inv]
      _ = _ := by rw [hlin]
  rw [hrew]
  intro n
  simp only [Ann7.mul_coeff, Ann7.ofQ7_coeff]
  rw [tsum_eq_single (0 : ℤ)]
  · simp only [↓reduceIte, sub_zero, Ann7.invSubSevenMul]
    split_ifs with hn
    · rw [norm_mul, PadicInt.norm_coe, norm_pow, PadicInt.norm_coe]
      have h7d : ‖(7 : ℤ_[7]) * (m₀ - m₁)‖ ≤ (7 : ℝ)⁻¹ :=
        (toZMod_eq_zero_iff_norm_le _).mp ((toZMod_eq_zero_iff_dvd_seven _).mpr (dvd_mul_right 7 _))
      have h7m : ‖(7 : ℤ_[7]) * m₀‖ ≤ (7 : ℝ)⁻¹ :=
        (toZMod_eq_zero_iff_norm_le _).mp ((toZMod_eq_zero_iff_dvd_seven _).mpr (dvd_mul_right 7 m₀))
      let r : ℕ := (-n - 1).toNat
      have hw : wAnn (-n) = Real.sqrt 7 * (Real.sqrt 7) ^ r := by
        have hn' : -n = ((r + 1 : ℕ) : ℤ) := by omega
        rw [hn', wAnn, zpow_natCast, pow_succ']
      rw [hw]
      have h7s : (7 : ℝ)⁻¹ * Real.sqrt 7 = (Real.sqrt 7)⁻¹ := by
        have hs0 : Real.sqrt 7 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        field_simp [hs0]; rw [Real.sq_sqrt (by norm_num)]
      have hpow1 : ((Real.sqrt 7)⁻¹) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by
        rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by norm_num))
      calc ‖(7 : ℤ_[7]) * (m₀ - m₁)‖ * ‖(7 : ℤ_[7]) * m₀‖ ^ r * (Real.sqrt 7 * (Real.sqrt 7) ^ r)
          ≤ (7 : ℝ)⁻¹ * ((7 : ℝ)⁻¹) ^ r * (Real.sqrt 7 * (Real.sqrt 7) ^ r) := by gcongr
        _ = ((7 : ℝ)⁻¹ * Real.sqrt 7) * ((7 : ℝ)⁻¹ * Real.sqrt 7) ^ r := by rw [mul_pow]; ring
        _ = (Real.sqrt 7)⁻¹ * ((Real.sqrt 7)⁻¹) ^ r := by rw [h7s]
        _ ≤ (Real.sqrt 7)⁻¹ * 1 := mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = (Real.sqrt 7)⁻¹ := mul_one _
    · simp
  · intro k hk; simp [hk]

/-- **Multi-Pair Annulus Log Residue Theorem**:
For ANY finite set `IQ` of pairs `(m₁ k, m₀ k)` in a single disk and `u ∈ ℤ_[7][[T]]` with
`u(0) ≡ 1 (mod 7)`, `res0 (logTruncAnn N f * ofPS η) → -∑ k ∈ IQ, (intPS η (m₁ k) - intPS η (m₀ k))`. -/
theorem Ann7.annulus_log_residue_multi_eq_neg_intPS {ι : Type*} (IQ : Finset ι)
    (m₁ m₀ : ι → ℤ_[7]) (u η : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) = 1) :
    let f : Ann7 := (∏ k ∈ IQ, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))) * Ann7.ofPS u
    Tendsto (fun N : ℕ => Ann7.res0 (Ann7.logTruncAnn N f * Ann7.ofPS η))
      atTop (nhds (-∑ k ∈ IQ, ((intPS η (m₁ k) - intPS η (m₀ k) : ℤ_[7]) : ℚ_[7]))) := by
  intro f
  have hu_unit : IsUnit u :=
    PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (by rw [hu]; decide))
  let invU : PowerSeries ℤ_[7] := hu_unit.unit⁻¹.1
  let P : Ann7 := ∏ k ∈ IQ, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))
  let invP : Ann7 := ∏ k ∈ IQ, (Ann7.linSubSevenMul (m₀ k) * Ann7.invSubSevenMul (m₁ k))
  let invF : Ann7 := invP * Ann7.ofPS invU
  have hP_inv : P * invP = 1 := by
    dsimp only [P, invP]; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ?_
    calc (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k)) *
          (Ann7.linSubSevenMul (m₀ k) * Ann7.invSubSevenMul (m₁ k))
        = (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₁ k)) *
          (Ann7.linSubSevenMul (m₀ k) * Ann7.invSubSevenMul (m₀ k)) := by ring
      _ = 1 := by rw [Ann7.linSubSevenMul_mul_inv, Ann7.linSubSevenMul_mul_inv, mul_one]
  have hu1 : Ann7.ofPS u * Ann7.ofPS invU = 1 := by rw [← Ann7.ofPS_mul, hu_unit.mul_val_inv, Ann7.ofPS_one]
  have hf_inv : f * invF = 1 := by
    calc f * invF = (P * invP) * (Ann7.ofPS u * Ann7.ofPS invU) := by dsimp only [f, invF]; ring
      _ = 1 := by rw [hP_inv, hu1, mul_one]
  -- Step 1: Logarithmic derivative of `P` by induction on `s : Finset ι`!
  have hdP_gen : ∀ s : Finset ι,
      Ann7.derivAnn (∏ k ∈ s, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))) *
        (∏ k ∈ s, (Ann7.linSubSevenMul (m₀ k) * Ann7.invSubSevenMul (m₁ k))) =
      ∑ k ∈ s, (Ann7.invSubSevenMul (m₁ k) - Ann7.invSubSevenMul (m₀ k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Ann7.derivAnn_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Ann7.derivAnn_mul]
      set fa := Ann7.linSubSevenMul (m₁ a) * Ann7.invSubSevenMul (m₀ a)
      set ifa := Ann7.linSubSevenMul (m₀ a) * Ann7.invSubSevenMul (m₁ a)
      set Ps := ∏ k ∈ s, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))
      set iPs := ∏ k ∈ s, (Ann7.linSubSevenMul (m₀ k) * Ann7.invSubSevenMul (m₁ k))
      have hfa_inv : fa * ifa = 1 := by
        dsimp only [fa, ifa]
        calc _ = (Ann7.linSubSevenMul (m₁ a) * Ann7.invSubSevenMul (m₁ a)) *
            (Ann7.linSubSevenMul (m₀ a) * Ann7.invSubSevenMul (m₀ a)) := by ring
          _ = 1 := by rw [Ann7.linSubSevenMul_mul_inv, Ann7.linSubSevenMul_mul_inv, mul_one]
      have hPs_inv : Ps * iPs = 1 := by
        dsimp only [Ps, iPs]; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun k _ => ?_
        calc _ = (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₁ k)) *
            (Ann7.linSubSevenMul (m₀ k) * Ann7.invSubSevenMul (m₀ k)) := by ring
          _ = 1 := by rw [Ann7.linSubSevenMul_mul_inv, Ann7.linSubSevenMul_mul_inv, mul_one]
      have hdfa : Ann7.derivAnn fa * ifa = Ann7.invSubSevenMul (m₁ a) - Ann7.invSubSevenMul (m₀ a) := by
        have hinv_d : Ann7.derivAnn (Ann7.invSubSevenMul (m₀ a)) =
            -(Ann7.invSubSevenMul (m₀ a) * Ann7.invSubSevenMul (m₀ a)) := by
          have h0 := congrArg Ann7.derivAnn (Ann7.linSubSevenMul_mul_inv (m₀ a))
          rw [Ann7.derivAnn_mul, Ann7.derivAnn_linSubSevenMul, one_mul, Ann7.derivAnn_one] at h0
          have h1 := congrArg (fun x => x * Ann7.invSubSevenMul (m₀ a)) h0
          have h2 := Ann7.linSubSevenMul_mul_inv (m₀ a)
          linear_combination h1 - Ann7.derivAnn (Ann7.invSubSevenMul (m₀ a)) * h2
        dsimp only [fa, ifa]
        rw [Ann7.derivAnn_mul, Ann7.derivAnn_linSubSevenMul, one_mul, hinv_d]
        have h1 := Ann7.linSubSevenMul_mul_inv (m₁ a)
        have h0 := Ann7.linSubSevenMul_mul_inv (m₀ a)
        calc (Ann7.invSubSevenMul (m₀ a) + Ann7.linSubSevenMul (m₁ a) * -(Ann7.invSubSevenMul (m₀ a) * Ann7.invSubSevenMul (m₀ a))) *
              (Ann7.linSubSevenMul (m₀ a) * Ann7.invSubSevenMul (m₁ a))
            = (Ann7.linSubSevenMul (m₀ a) * Ann7.invSubSevenMul (m₀ a)) * Ann7.invSubSevenMul (m₁ a) -
              (Ann7.linSubSevenMul (m₁ a) * Ann7.invSubSevenMul (m₁ a)) *
              (Ann7.linSubSevenMul (m₀ a) * Ann7.invSubSevenMul (m₀ a)) * Ann7.invSubSevenMul (m₀ a) := by ring
          _ = Ann7.invSubSevenMul (m₁ a) - Ann7.invSubSevenMul (m₀ a) := by rw [h1, h0]; ring
      calc (Ann7.derivAnn fa * Ps + fa * Ann7.derivAnn Ps) * (ifa * iPs)
          = (Ann7.derivAnn fa * ifa) * (Ps * iPs) + (fa * ifa) * (Ann7.derivAnn Ps * iPs) := by ring
        _ = (Ann7.invSubSevenMul (m₁ a) - Ann7.invSubSevenMul (m₀ a)) +
            ∑ k ∈ s, (Ann7.invSubSevenMul (m₁ k) - Ann7.invSubSevenMul (m₀ k)) := by
              rw [hdfa, hPs_inv, hfa_inv, ih]; ring
  have hdP : Ann7.derivAnn P * invP = ∑ k ∈ IQ, (Ann7.invSubSevenMul (m₁ k) - Ann7.invSubSevenMul (m₀ k)) :=
    hdP_gen IQ
  have hdlog : Ann7.derivAnn f * invF =
      (∑ k ∈ IQ, (Ann7.invSubSevenMul (m₁ k) - Ann7.invSubSevenMul (m₀ k))) +
      Ann7.ofPS (derivPS u * invU) := by
    dsimp only [f, invF]
    rw [Ann7.derivAnn_mul, Ann7.derivAnn_ofPS, Ann7.ofPS_mul]
    calc (Ann7.derivAnn P * Ann7.ofPS u + P * Ann7.ofPS (derivPS u)) * (invP * Ann7.ofPS invU)
        = (Ann7.derivAnn P * invP) * (Ann7.ofPS u * Ann7.ofPS invU) +
          (P * invP) * (Ann7.ofPS (derivPS u) * Ann7.ofPS invU) := by ring
      _ = _ := by rw [hdP, hu1, hP_inv]; ring
  -- Step 2: Bound `P - 1` and `ofPS u - 1` by `(Real.sqrt 7)⁻¹`!
  have hP_b_gen : ∀ s : Finset ι,
      ((∏ k ∈ s, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))) - 1).BoundedBy (Real.sqrt 7)⁻¹ := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro n; simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact Ann7.boundedBy_sub_one_mul (Ann7.boundedBy_lin_inv_sub_one (m₁ a) (m₀ a)) ih
  have hP_b : (P - 1).BoundedBy (Real.sqrt 7)⁻¹ := hP_b_gen IQ
  have hε_b : (Ann7.ofPS u - 1).BoundedBy (Real.sqrt 7)⁻¹ := fun n => by
    simp only [Ann7.sub_coeff, Ann7.ofPS, Ann7.one_coeff]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [le_refl, ↓reduceIte, Int.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff,
        neg_zero, wAnn_zero, mul_one, ← PadicInt.coe_one, ← PadicInt.coe_sub, PadicInt.norm_coe]
      have hd7 : (7 : ℤ_[7]) ∣ (PowerSeries.constantCoeff u - 1) :=
        (toZMod_eq_zero_iff_dvd_seven _).mp (by rw [map_sub, hu, map_one, sub_self])
      have hle7 : ‖PowerSeries.constantCoeff u - 1‖ ≤ (7 : ℝ)⁻¹ :=
        (toZMod_eq_zero_iff_norm_le _).mp ((toZMod_eq_zero_iff_dvd_seven _).mpr hd7)
      have h7s : (7 : ℝ)⁻¹ ≤ (Real.sqrt 7)⁻¹ := by
        rw [inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact hle7.trans h7s
    · by_cases hpos : 0 ≤ n
      · simp only [hpos, hn0, ↓reduceIte, sub_zero, PadicInt.norm_coe]
        have hge1 : 1 ≤ n.toNat := by omega
        have hw : wAnn (-n) = ((Real.sqrt 7)⁻¹) ^ n.toNat := by
          have hn' : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hpos).symm
          rw [hn', wAnn, zpow_neg, zpow_natCast, ← inv_pow, Int.toNat_natCast]
        rw [hw]
        have hpow : ((Real.sqrt 7)⁻¹) ^ n.toNat ≤ (Real.sqrt 7)⁻¹ := by
          calc ((Real.sqrt 7)⁻¹) ^ n.toNat ≤ ((Real.sqrt 7)⁻¹) ^ 1 :=
                pow_le_pow_of_le_one (by positivity)
                  (by rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by norm_num)) hge1
            _ = (Real.sqrt 7)⁻¹ := pow_one _
        calc ‖PowerSeries.coeff n.toNat u‖ * ((Real.sqrt 7)⁻¹) ^ n.toNat
            ≤ 1 * (Real.sqrt 7)⁻¹ := mul_le_mul (PadicInt.norm_le_one _) hpow (by positivity) (by norm_num)
          _ = (Real.sqrt 7)⁻¹ := one_mul _
      · simp only [hpos, hn0, ↓reduceIte, sub_zero, norm_zero, zero_mul]; positivity
  have hf1_b : (-(f - 1)).BoundedBy (Real.sqrt 7)⁻¹ :=
    Ann7.boundedBy_neg (Ann7.boundedBy_sub_one_mul hP_b hε_b)
  -- Step 3: Integration by parts + geometric tail bound!
  let F : Ann7 := Ann7.intAnnPS η
  have hIBP : ∀ N : ℕ,
      Ann7.res0 (Ann7.logTruncAnn N f * Ann7.ofPS η) =
      (-∑ k ∈ IQ, ((intPS η (m₁ k) - intPS η (m₀ k) : ℤ_[7]) : ℚ_[7])) +
      Ann7.res0 ((-(f - 1)) ^ N * ((Ann7.derivAnn f * invF) * F)) := fun N => by
    have h0 : Ann7.res0 (Ann7.derivAnn (Ann7.logTruncAnn N f * F)) = 0 := Ann7.res0_derivAnn _
    rw [Ann7.derivAnn_mul, Ann7.res0_add, Ann7.derivAnn_intAnnPS] at h0
    have hdL : Ann7.derivAnn (Ann7.logTruncAnn N f) = (1 - (-(f - 1)) ^ N) * (Ann7.derivAnn f * invF) := by
      have hm := Ann7.mul_derivAnn_logTruncAnn N f
      calc Ann7.derivAnn (Ann7.logTruncAnn N f)
          = (f * invF) * Ann7.derivAnn (Ann7.logTruncAnn N f) := by rw [hf_inv, one_mul]
        _ = invF * (f * Ann7.derivAnn (Ann7.logTruncAnn N f)) := by ring
        _ = invF * ((1 - (-(f - 1)) ^ N) * Ann7.derivAnn f) := by rw [hm]
        _ = _ := by ring
    have hmain : Ann7.res0 ((Ann7.derivAnn f * invF) * F) =
        ∑ k ∈ IQ, ((intPS η (m₁ k) - intPS η (m₀ k) : ℤ_[7]) : ℚ_[7]) := by
      rw [hdlog, add_mul, Ann7.res0_add, Ann7.res0_ofPS_mul_intAnnPS, add_zero, Finset.sum_mul, Ann7.res0_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_mul, Ann7.res0_sub, Ann7.res0_invSubSevenMul_mul_intAnnPS,
        Ann7.res0_invSubSevenMul_mul_intAnnPS, PadicInt.coe_sub]
    have hres_d : Ann7.res0 (Ann7.derivAnn (Ann7.logTruncAnn N f) * F) =
        (∑ k ∈ IQ, ((intPS η (m₁ k) - intPS η (m₀ k) : ℤ_[7]) : ℚ_[7])) -
        Ann7.res0 ((-(f - 1)) ^ N * ((Ann7.derivAnn f * invF) * F)) := by
      rw [hdL, sub_mul, one_mul, sub_mul, Ann7.res0_sub, hmain, mul_assoc]
    linear_combination h0 - hres_d
  let G : Ann7 := (Ann7.derivAnn f * invF) * F
  have hG_b : ∃ C : ℝ, 0 ≤ C ∧ G.BoundedBy C :=
    ⟨∑' n : ℤ, ‖G.coeff n‖ * wAnn (-n),
      tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (wAnn_nonneg _)),
      fun n => G.summable_weighted.le_tsum n (fun _ _ => mul_nonneg (norm_nonneg _) (wAnn_nonneg _))⟩
  rcases hG_b with ⟨C, hC, hGb⟩
  have hrem0 : Tendsto (fun N : ℕ => Ann7.res0 ((-(f - 1)) ^ N * G)) atTop (nhds 0) := by
    have hlt1 : (Real.sqrt 7)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have ht0 : Tendsto (fun N : ℕ => (C / Real.sqrt 7) * ((Real.sqrt 7)⁻¹) ^ N) atTop (nhds 0) := by
      simpa using ((summable_geometric_of_lt_one (by positivity) hlt1).tendsto_atTop_zero.const_mul (C / Real.sqrt 7))
    rw [Metric.tendsto_atTop] at ht0 ⊢
    intro ε hε
    rcases ht0 ε hε with ⟨M, hM⟩
    refine ⟨M, fun N hN => ?_⟩
    rw [dist_zero_right]
    have hbn := Ann7.boundedBy_mul (by positivity) hC (Ann7.boundedBy_pow (by positivity) hf1_b N) hGb
    have hle : ‖Ann7.res0 ((-(f - 1)) ^ N * G)‖ ≤ (C / Real.sqrt 7) * ((Real.sqrt 7)⁻¹) ^ N := by
      have h1 := Ann7.norm_res0_le hbn
      calc ‖Ann7.res0 ((-(f - 1)) ^ N * G)‖ ≤ ((Real.sqrt 7)⁻¹) ^ N * C / Real.sqrt 7 := h1
        _ = (C / Real.sqrt 7) * ((Real.sqrt 7)⁻¹) ^ N := by ring
    have hlt : (C / Real.sqrt 7) * ((Real.sqrt 7)⁻¹) ^ N < ε := by
      have h1 := hM N hN; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact lt_of_le_of_lt hle hlt
  have htot := hrem0.const_add (-∑ k ∈ IQ, ((intPS η (m₁ k) - intPS η (m₀ k) : ℤ_[7]) : ℚ_[7]))
  rw [add_zero] at htot
  exact htot.congr (fun N => (hIBP N).symm)

/-- **Abel Theorem for Tiny Principal Divisors on `Q_f(ℚ_[7])`**:
If `f ∈ (QfFuncField ℚ_[7])ˣ` has principal divisor
`divFuncRaw f = ∑ k ∈ I, ([diskParamPt (Q_d k) (m₁ k)] - [diskParamPt (Q_d k) (m₀ k)])`,
then for every `i : Fin 3`, `∑ k ∈ I, (intOmega (Q_d k) i (m₁ k) - intOmega (Q_d k) i (m₀ k)) = 0`! -/
theorem abel_tiny_principal {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7])
    (f : (Stage2.QfFuncField ℚ_[7])ˣ)
    (hf : Stage2.divFuncRaw f =
      ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) -
                Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ)))
    (i : Fin 3) :
    ∑ k ∈ I, (intOmega (Q_d k) i (m₁ k) - intOmega (Q_d k) i (m₀ k)) = 0 := by
  obtain ⟨d, A, B, hA_ne, hB_ne, _, c, hc, _, uA, uB, _, hcf, _, hQ_spec⟩ :=
    exists_tiny_func_decomp I Q_d m₁ m₀ f hf
  have huB : ∀ Q : Disk11, PadicInt.toZMod (PowerSeries.constantCoeff (uB Q)) ≠ 0 :=
    fun Q => (hQ_spec Q).2.1
  have hA_fac : ∀ Q : Disk11,
      evalV_PS d A Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uA Q :=
    fun Q => (hQ_spec Q).2.2.2.1
  have hB_fac : ∀ Q : Disk11,
      evalV_PS d B Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uB Q :=
    fun Q => (hQ_spec Q).2.2.2.2
  have hf_div : Stage2.divFuncRaw (Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
      Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne) =
      ∑ k ∈ I, (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) -
                Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ)) := by
    rw [← hf]; ext p
    have hu : Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) hA_ne /
        Stage2.toFuncFieldUnit d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) hB_ne =
        Units.mk0 (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c)
          (fun h0 => hc ((algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7])).injective (h0.trans (map_zero _).symm))) * f := by
      ext; exact hcf.symm
    rw [Stage2.divFuncRaw_apply, Stage2.divFuncRaw_apply, hu, Stage2.ordAt_mul, Stage2.ordAt_const p hc, zero_add]
  let fQ : Disk11 → Ann7 := fun Q =>
    let IQ := I.filter (fun k => Q_d k = Q)
    let uBInv := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).unit⁻¹.1
    (∏ k ∈ IQ, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))) * Ann7.ofPS (uA Q * uBInv)
  have hu_one : ∀ Q : Disk11,
      let uBInv := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).unit⁻¹.1
      PadicInt.toZMod (PowerSeries.constantCoeff (uA Q * uBInv)) = 1 := fun Q => by
    let uBInv := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).unit⁻¹.1
    have hmul1 : uB Q * uBInv = 1 :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).mul_val_inv
    have hc_eq : PadicInt.toZMod (PowerSeries.constantCoeff (uA Q)) =
        PadicInt.toZMod (PowerSeries.constantCoeff (uB Q)) := by
      have h := congrArg (PowerSeries.coeff 0) (hQ_spec Q).2.2.1
      simpa only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] using h
    have hprod1 : PadicInt.toZMod (PowerSeries.constantCoeff (uB Q)) *
        PadicInt.toZMod (PowerSeries.constantCoeff uBInv) = 1 := by
      rw [← map_mul, ← map_mul, hmul1, map_one, map_one]
    dsimp only
    rw [map_mul, map_mul, hc_eq, hprod1]
  have hlim_Q : ∀ Q : Disk11,
      Tendsto (fun N : ℕ => Ann7.res0 (Ann7.logTruncAnn N (fQ Q) * Ann7.ofPS ((diskSpec Q).omegaPullPS i)))
        atTop (nhds (-∑ k ∈ I.filter (fun k => Q_d k = Q),
          ((intOmega (Q_d k) i (m₁ k) - intOmega (Q_d k) i (m₀ k) : ℤ_[7]) : ℚ_[7]))) := fun Q => by
    have h := Ann7.annulus_log_residue_multi_eq_neg_intPS (I.filter (fun k => Q_d k = Q)) m₁ m₀
      (uA Q * (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr (huB Q))).unit⁻¹.1)
      ((diskSpec Q).omegaPullPS i) (hu_one Q)
    have hsum_eq : (∑ k ∈ I.filter (fun k => Q_d k = Q),
          ((intPS ((diskSpec Q).omegaPullPS i) (m₁ k) - intPS ((diskSpec Q).omegaPullPS i) (m₀ k) : ℤ_[7]) : ℚ_[7])) =
        ∑ k ∈ I.filter (fun k => Q_d k = Q),
          ((intOmega (Q_d k) i (m₁ k) - intOmega (Q_d k) i (m₀ k) : ℤ_[7]) : ℚ_[7]) :=
      Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]; rfl
    rwa [hsum_eq] at h
  have hlim_sum : Tendsto (fun N : ℕ => ∑ Q : Disk11,
      Ann7.res0 (Ann7.logTruncAnn N (fQ Q) * Ann7.ofPS ((diskSpec Q).omegaPullPS i)))
      atTop (nhds (∑ Q : Disk11, -∑ k ∈ I.filter (fun k => Q_d k = Q),
        ((intOmega (Q_d k) i (m₁ k) - intOmega (Q_d k) i (m₀ k) : ℤ_[7]) : ℚ_[7]))) := by
    have hsum_t : ∀ (s : Finset Disk11) (F : Disk11 → ℕ → ℚ_[7]) (L : Disk11 → ℚ_[7]),
        (∀ Q ∈ s, Tendsto (F Q) atTop (nhds (L Q))) →
        Tendsto (fun N => ∑ Q ∈ s, F Q N) atTop (nhds (∑ Q ∈ s, L Q)) := by
      intro s F L hF
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        simp_rw [Finset.sum_insert hx]
        exact (hF x (Finset.mem_insert_self x s)).add
          (ih fun Q hQ => hF Q (Finset.mem_insert_of_mem hQ))
    exact hsum_t Finset.univ _ _ fun Q _ => hlim_Q Q
  have hlim_zero : Tendsto (fun N : ℕ => ∑ Q : Disk11,
      Ann7.res0 (Ann7.logTruncAnn N (fQ Q) * Ann7.ofPS ((diskSpec Q).omegaPullPS i))) atTop (nhds 0) :=
    tendsto_const_nhds.congr (fun N =>
      (grt_logTrunc_omega I Q_d m₁ m₀ d A B hA_ne hB_ne uA uB huB hA_fac hB_fac hf_div N i).symm)
  have heq0 : (∑ Q : Disk11, -∑ k ∈ I.filter (fun k => Q_d k = Q),
      ((intOmega (Q_d k) i (m₁ k) - intOmega (Q_d k) i (m₀ k) : ℤ_[7]) : ℚ_[7])) = 0 :=
    tendsto_nhds_unique hlim_sum hlim_zero
  rw [Finset.sum_neg_distrib, neg_eq_zero,
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), ← PadicInt.coe_sum] at heq0
  exact PadicInt.coe_inj.mp heq0

end BdmtvSplitCartan13.Stage4

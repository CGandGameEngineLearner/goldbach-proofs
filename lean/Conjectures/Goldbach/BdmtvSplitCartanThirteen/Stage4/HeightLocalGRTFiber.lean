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

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 4 Local Height GRT: Finite-`y0` Fiber Trace Matching

1. Smoothness and no-triple-root identities on `Q_f(ℚ_[7])`:
   `qfDy_ne_zero_of_qfDx_eq_zero`, `qfDxx_ne_zero_of_qfDx_eq_zero`,
   `quad_disc_ne_zero_of_factor_qfPoly`, and affine disk coordinate specs (`disk_aff_ps_spec`,
   `ptLaurentEmb_dx_eq_omegaPull2_mul_Q_Y`, `ptLaurentEmb_dy_order_at_ramified`).
2. Formal power series Hensel lifting (`ps_hensel_qf_x`, `ps_hensel_unique_x`,
   `ps_hensel_unique_y`) and direct composition solver (`ps_solve_comp`).
3. Unified finite-`y0` fiber trace matching (`nonpole_linear_res_zero`, `nonpole_quad_res_zero`,
   `pole_linear_res_match`, `pole_ramified_quad_res_match`, and `finite_fiber_res_match`).
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical

/-! ## Section 1: Smoothness, No Triple Roots, and Affine Disk Coordinates -/

/-- On `Q_f(ℚ_[7])`, if `Q(x, y, 1) = 0` and `Q_X(x, y, 1) = 0`, then `Q_Y(x, y, 1) ≠ 0`. -/
theorem qfDy_ne_zero_of_qfDx_eq_zero {x y : ℚ_[7]}
    (hQ : qfPoly x y 1 = 0) (hDx : qfDx x y 1 = 0) : qfDy x y 1 ≠ 0 := by
  intro hDy
  have heul : 4 * qfPoly x y 1 = x * qfDx x y 1 + y * qfDy x y 1 + qfDz x y 1 := by
    unfold qfPoly qfDx qfDy qfDz; ring
  have hDz : qfDz x y 1 = 0 := by linear_combination -heul + 4 * hQ - x * hDx - y * hDy
  have hsm := Stage2.qf_smooth_away_13 (by norm_num : (13 : ℚ_[7]) ≠ 0) hQ hDx hDy hDz
  exact one_ne_zero hsm.2.2

/-- On `Q_f(ℚ_[7])`, no affine point is a triple root of `Q(X, y, 1)` (`Q = Q_X = Q_XX = 0` is impossible). -/
theorem qfDxx_ne_zero_of_qfDx_eq_zero {x y : ℚ_[7]}
    (hQ : qfPoly x y 1 = 0) (hDx : qfDx x y 1 = 0) :
    6 * x - 2 * (y ^ 2 + 3) ≠ 0 := by
  intro hDxx
  have hx : 3 * x - (y ^ 2 + 3) = 0 := by linear_combination (1 / 2 : ℚ_[7]) * hDxx
  have hp1 : -3 * y ^ 4 + 9 * y ^ 3 - 18 * y ^ 2 + 18 * y - 18 = 0 := by
    unfold qfDx at hDx
    linear_combination 9 * hDx - 3 * (3 * x - (y ^ 2 + 3)) * hx
  have hp2 : -2 * y ^ 6 + 9 * y ^ 5 - 18 * y ^ 4 + 45 * y ^ 3 - 18 * y ^ 2 - 27 * y = 0 := by
    unfold qfPoly at hQ
    linear_combination 27 * hQ - (9 * x ^ 2 - 6 * (y ^ 2 + 3) * x + (9 * y ^ 3 - 2 * y ^ 4 - 12 * y ^ 2 + 18 * y - 9)) * hx
  have hbez : (8871714 : ℚ_[7]) = 0 := by
    linear_combination
      (-5386 * y ^ 5 + 43897 * y ^ 4 - 108168 * y ^ 3 + 193905 * y ^ 2 - 292128 * y - 492873) * hp1 +
      (8079 * y ^ 3 - 53727 * y ^ 2 + 93780 * y - 133830) * hp2
  norm_num at hbez

/-- If `Q(X, y0 + u, 1) = (X - aPS) * (X^2 + bPS * X + cPS)` over `ℚ_[7][[u]]`, then
the quadratic discriminant `bPS^2 - 4 * cPS` is nonzero in `ℚ_[7][[u]]`. -/
theorem quad_disc_ne_zero_of_factor_qfPoly (y0 : ℚ_[7])
    (aPS bPS cPS : PowerSeries ℚ_[7])
    (hfac : ∀ t : PowerSeries ℚ_[7],
      qfPoly t (PowerSeries.C y0 + PowerSeries.X) 1 = (t - aPS) * (t ^ 2 + bPS * t + cPS)) :
    bPS ^ 2 - 4 * cPS ≠ 0 := by
  intro hΔ
  let yPS : PowerSeries ℚ_[7] := PowerSeries.C y0 + PowerSeries.X
  let xPS : PowerSeries ℚ_[7] := PowerSeries.C (-(1 / 2 : ℚ_[7])) * bPS
  have h2xb : 2 * xPS + bPS = 0 := by
    dsimp only [xPS]
    have h2 : (2 : PowerSeries ℚ_[7]) * PowerSeries.C (-(1 / 2 : ℚ_[7])) = -1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    calc 2 * (PowerSeries.C (-(1 / 2 : ℚ_[7])) * bPS) + bPS
        = (2 * PowerSeries.C (-(1 / 2 : ℚ_[7]))) * bPS + bPS := by ring
      _ = (-1) * bPS + bPS := by rw [h2]
      _ = 0 := by ring
  have hq2x : xPS ^ 2 + bPS * xPS + cPS = 0 := by
    have h4 : 4 * (xPS ^ 2 + bPS * xPS + cPS) = (2 * xPS + bPS) ^ 2 - (bPS ^ 2 - 4 * cPS) := by ring
    rw [h2xb, hΔ, zero_pow two_ne_zero, sub_zero] at h4
    have h4inv : PowerSeries.C ((1 / 4 : ℚ_[7])) * (4 : PowerSeries ℚ_[7]) = 1 := by
      rw [← map_ofNat PowerSeries.C 4, ← map_mul]; norm_num
    calc xPS ^ 2 + bPS * xPS + cPS
        = (PowerSeries.C (1 / 4 : ℚ_[7]) * 4) * (xPS ^ 2 + bPS * xPS + cPS) := by rw [h4inv, one_mul]
      _ = PowerSeries.C (1 / 4 : ℚ_[7]) * (4 * (xPS ^ 2 + bPS * xPS + cPS)) := mul_assoc _ _ _
      _ = 0 := by rw [h4, mul_zero]
  have hQ_x : qfPoly xPS yPS 1 = 0 := by
    rw [hfac xPS, hq2x, mul_zero]
  -- Extract coefficients of `t` from `hfac` at `t = 0, 1, -1` to identify `qfDx xPS yPS 1 = 0`.
  have h0 := hfac 0
  have h1 := hfac 1
  have hm1 := hfac (-1)
  have hcb : -aPS + bPS = -(yPS ^ 2 + 3) := by
    have hd : (qfPoly 1 yPS 1 + qfPoly (-1) yPS 1 - 2 * qfPoly 0 yPS 1) =
        ((1 - aPS) * (1 ^ 2 + bPS * 1 + cPS) + (-1 - aPS) * ((-1) ^ 2 + bPS * (-1) + cPS) -
          2 * ((0 - aPS) * (0 ^ 2 + bPS * 0 + cPS))) := by rw [h1, hm1, h0]
    unfold qfPoly at hd
    have h2eq : 2 * (-aPS + bPS) = 2 * (-(yPS ^ 2 + 3)) := by linear_combination -hd
    have h2inv : PowerSeries.C (1 / 2 : ℚ_[7]) * (2 : PowerSeries ℚ_[7]) = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    have hmul := congrArg (PowerSeries.C (1 / 2 : ℚ_[7]) * ·) h2eq
    simpa only [← mul_assoc, h2inv, one_mul] using hmul
  have hcc : -aPS * bPS + cPS = yPS ^ 3 + 2 * yPS + 1 := by
    have hd : (qfPoly 1 yPS 1 - qfPoly (-1) yPS 1) =
        ((1 - aPS) * (1 ^ 2 + bPS * 1 + cPS) - (-1 - aPS) * ((-1) ^ 2 + bPS * (-1) + cPS)) := by
      rw [h1, hm1]
    unfold qfPoly at hd
    have h2eq : 2 * (-aPS * bPS + cPS) = 2 * (yPS ^ 3 + 2 * yPS + 1) := by linear_combination -hd
    have h2inv : PowerSeries.C (1 / 2 : ℚ_[7]) * (2 : PowerSeries ℚ_[7]) = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    have hmul := congrArg (PowerSeries.C (1 / 2 : ℚ_[7]) * ·) h2eq
    simpa only [← mul_assoc, h2inv, one_mul] using hmul
  have hDx_x : qfDx xPS yPS 1 = 0 := by
    unfold qfDx
    calc _ = 3 * xPS ^ 2 + 2 * xPS * (-aPS + bPS) + (-aPS * bPS + cPS) := by
            rw [hcb, hcc]; ring
      _ = (xPS ^ 2 + bPS * xPS + cPS) + (xPS - aPS) * (2 * xPS + bPS) := by ring
      _ = 0 := by rw [hq2x, h2xb]; ring
  have hder := congrArg psDeriv hQ_x
  rw [psDeriv_qfPoly, psDeriv_one, mul_zero, add_zero, hDx_x, zero_mul, zero_add, psDeriv_zero] at hder
  have hyder : psDeriv yPS = 1 := by
    dsimp only [yPS]; rw [psDeriv_add, psDeriv_C, psDeriv_X, zero_add]
  rw [hyder, mul_one] at hder
  -- Evaluate at `u = 0` (`constantCoeff`) to contradict `qfDy_ne_zero_of_qfDx_eq_zero`!
  have hy0 : PowerSeries.constantCoeff yPS = y0 := by simp [yPS]
  have hQ0 : qfPoly (PowerSeries.constantCoeff xPS) y0 1 = 0 := by
    have h := congrArg PowerSeries.constantCoeff hQ_x
    rw [Stage2.map_qfPoly, map_one, map_zero, hy0] at h; exact h
  have hDx0 : qfDx (PowerSeries.constantCoeff xPS) y0 1 = 0 := by
    have h := congrArg PowerSeries.constantCoeff hDx_x
    unfold qfDx at h ⊢
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero, hy0] using h
  have hDy0 : qfDy (PowerSeries.constantCoeff xPS) y0 1 = 0 := by
    have h := congrArg PowerSeries.constantCoeff hder
    unfold qfDy at h ⊢
    simpa only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat, map_zero, hy0] using h
  exact qfDy_ne_zero_of_qfDx_eq_zero hQ0 hDx0 hDy0

/-- Coordinate specification on an affine disk point `(Q, m)` (`evalPS (7*m) zPS ≠ 0`). -/
theorem disk_aff_ps_spec (Q : Disk11) (m : ℤ_[7])
    (hz0 : evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS ≠ 0) :
    let x0 : ℚ_[7] := (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).xPS : ℚ_[7]) /
      (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS : ℚ_[7])
    let y0 : ℚ_[7] := (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).yPS : ℚ_[7]) /
      (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS : ℚ_[7])
    let ω2 : PowerSeries ℚ_[7] :=
      PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS 2))
    ∃ (xPS yPS : PowerSeries ℚ_[7]) (hQ0 : qfPoly x0 y0 1 = 0),
      PowerSeries.coeff 0 xPS = x0 ∧
      PowerSeries.coeff 0 yPS = y0 ∧
      qfPoly xPS yPS 1 = 0 ∧
      ptLaurentEmb Q m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7])) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] xPS ∧
      ptLaurentEmb Q m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] yPS ∧
      psDeriv yPS = -ω2 * qfDx xPS yPS 1 ∧
      psDeriv xPS = ω2 * qfDy xPS yPS 1 ∧
      PowerSeries.coeff 0 ω2 ≠ 0 ∧
      diskParamPt Q m = Stage2.mkAffPt x0 y0 hQ0 ∧
      Stage2.ptPlace (diskParamPt Q m) = Stage2.Place.fin (Stage2.affPtSpectrum x0 y0 hQ0) := by
  intro x0 y0 ω2
  let S := diskSpec Q
  let xQ : PowerSeries ℚ_[7] := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m S.xPS)
  let yQ : PowerSeries ℚ_[7] := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m S.yPS)
  let zQ : PowerSeries ℚ_[7] := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m S.zPS)
  have hconst_map : ∀ f : PowerSeries ℤ_[7],
      PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m f)) =
        (evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) := fun f => by
    rw [← congrFun PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      congrFun PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS]; rfl
  have hzQ0 : PowerSeries.constantCoeff zQ ≠ 0 := by
    rw [hconst_map]; exact fun h0 => hz0 (PadicInt.coe_inj.mp h0)
  have hzQ_u : IsUnit zQ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hzQ0)
  let invZQ : PowerSeries ℚ_[7] := hzQ_u.unit⁻¹.1
  have hinvZQ_mul : zQ * invZQ = 1 := hzQ_u.mul_val_inv
  let xPS : PowerSeries ℚ_[7] := xQ * invZQ
  let yPS : PowerSeries ℚ_[7] := yQ * invZQ
  have hinvZQ0 : PowerSeries.constantCoeff invZQ =
      ((evalPS (7 * m) (dvd_mul_right 7 m) S.zPS : ℚ_[7]))⁻¹ := by
    have hm := congrArg PowerSeries.constantCoeff hinvZQ_mul
    rw [map_mul, map_one, hconst_map] at hm
    exact eq_inv_of_mul_eq_one_right hm
  have hx0_eq : PowerSeries.coeff 0 xPS = x0 := by
    rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hconst_map, hinvZQ0]
    exact (div_eq_mul_inv _ _).symm
  have hy0_eq : PowerSeries.coeff 0 yPS = y0 := by
    rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hconst_map, hinvZQ0]
    exact (div_eq_mul_inv _ _).symm
  have hQ_xyz : qfPoly xQ yQ zQ = 0 := by
    have h1 := congrArg (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])) (congrArg (shiftPS m) S.qfPoly_PS)
    rw [Stage2.map_qfPoly, Stage2.map_qfPoly, map_zero, map_zero] at h1
    exact h1
  have hQ_ps : qfPoly xPS yPS 1 = 0 := by
    have hhom := Stage2.qfPoly_homog zQ xPS yPS 1
    have hzx : zQ * xPS = xQ := by dsimp only [xPS]; rw [mul_left_comm, hinvZQ_mul, mul_one]
    have hzy : zQ * yPS = yQ := by dsimp only [yPS]; rw [mul_left_comm, hinvZQ_mul, mul_one]
    rw [hzx, hzy, mul_one, hQ_xyz] at hhom
    have hmul := congrArg (invZQ ^ 4 * ·) hhom.symm
    rw [mul_zero, ← mul_assoc, ← mul_pow, mul_comm invZQ, hinvZQ_mul, one_pow, one_mul] at hmul
    exact hmul
  have hQ0 : qfPoly x0 y0 1 = 0 := by
    have h := congrArg PowerSeries.constantCoeff hQ_ps
    rw [Stage2.map_qfPoly, map_one, map_zero, ← congrFun PowerSeries.coeff_zero_eq_constantCoeff xPS,
      ← congrFun PowerSeries.coeff_zero_eq_constantCoeff yPS, hx0_eq, hy0_eq] at h
    exact h
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  have hinvZL : ofPSQ zQ * ofPSQ invZQ = 1 := by rw [← map_mul, hinvZQ_mul, map_one]
  have hzL_ne : ofPSQ zQ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinvZL; exact zero_ne_one hinvZL
  have haffX : ptLaurentEmb Q m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7])) =
      ofPSQ xPS := by
    rw [ptLaurentEmb_affX]
    change ofPSQ xQ / ofPSQ zQ = ofPSQ (xQ * invZQ)
    rw [div_eq_iff hzL_ne, map_mul, mul_assoc, mul_comm (ofPSQ invZQ), hinvZL, mul_one]
  have haffY : ptLaurentEmb Q m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) =
      ofPSQ yPS := by
    rw [ptLaurentEmb_affY]
    change ofPSQ yQ / ofPSQ zQ = ofPSQ (yQ * invZQ)
    rw [div_eq_iff hzL_ne, map_mul, mul_assoc, mul_comm (ofPSQ invZQ), hinvZL, mul_one]
  have hQX_emb : ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) = ofPSQ (qfDx xPS yPS 1) := by
    have hdef : Stage2.Q_X_func ℚ_[7] =
        algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.Q_X_aff ℚ_[7]) := rfl
    rw [hdef]
    unfold Stage2.Q_X_aff qfDx
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, haffX, haffY]
  have hdy : psDeriv yPS = -ω2 * qfDx xPS yPS 1 := by
    have h := ptLaurentEmb_omegaPull2_mul_Q_X Q m
    rw [haffY, hQX_emb, laurentDeriv_ofPS] at h
    have hL : ofPSQ (psDeriv yPS) = ofPSQ (-ω2 * qfDx xPS yPS 1) := by
      simp only [map_mul, map_neg]; linear_combination h
    exact ofPS_injective hL
  have hdx : psDeriv xPS = ω2 * qfDy xPS yPS 1 := by
    have hder := congrArg psDeriv hQ_ps
    rw [psDeriv_qfPoly, psDeriv_one, mul_zero, add_zero, psDeriv_zero, hdy] at hder
    have hfac : qfDx xPS yPS 1 * (psDeriv xPS - ω2 * qfDy xPS yPS 1) = 0 := by
      linear_combination hder
    have hqx_ne : qfDx xPS yPS 1 ≠ 0 := fun h0 => by
      have h1 : ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) = 0 := by rw [hQX_emb, h0, map_zero]
      exact Stage2.Q_X_func_ne_zero ℚ_[7] ((ptLaurentEmb Q m).injective (h1.trans (map_zero _).symm))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hqx_ne)
  have hω2_0 : PowerSeries.coeff 0 ω2 ≠ 0 := by
    rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp only [ω2, DiskSpec.omegaPullPS]
    simp only [map_mul, shiftPS_C, PowerSeries.map_C, PowerSeries.constantCoeff_C, hconst_map]
    have hsign_ne : (S.sign : ℚ_[7]) ≠ 0 := by
      have hs : S.sign ≠ 0 := by unfold DiskSpec.sign; cases S.chart <;> simp
      exact fun h0 => hs (PadicInt.coe_inj.mp h0)
    have hinv_ne : (evalPS (7 * m) (dvd_mul_right 7 m) S.invDQPS : ℚ_[7]) ≠ 0 := by
      have hm := congrArg (PowerSeries.constantCoeff.comp (shiftPS m)) S.invDQPS_mul
      simp only [RingHom.comp_apply, map_mul, map_one, constantCoeff_shiftPS] at hm
      intro h0
      have hzZ : evalPS (7 * m) (dvd_mul_right 7 m) S.invDQPS = 0 := PadicInt.coe_inj.mp h0
      rw [hzZ, zero_mul] at hm; exact zero_ne_one hm
    exact mul_ne_zero (mul_ne_zero hsign_ne (fun h0 => hz0 (PadicInt.coe_inj.mp h0))) hinv_ne
  have hpt : diskParamPt Q m = Stage2.mkAffPt x0 y0 hQ0 := by
    unfold diskParamPt Stage2.mkAffPt
    rw [Stage2.mkPt_eq_iff]
    have hz_ne : (evalPS (7 * m) (dvd_mul_right 7 m) S.zPS : ℚ_[7]) ≠ 0 :=
      fun h0 => hz0 (PadicInt.coe_inj.mp h0)
    refine ⟨(evalPS (7 * m) (dvd_mul_right 7 m) S.zPS : ℚ_[7]), hz_ne, ?_, ?_, ?_⟩
    · dsimp only [x0, diskParam, DiskSpec.param, S]; exact (mul_div_cancel₀ _ hz_ne).symm
    · dsimp only [y0, diskParam, DiskSpec.param, S]; exact (mul_div_cancel₀ _ hz_ne).symm
    · dsimp only [diskParam, DiskSpec.param, S]; ring
  have hpl : Stage2.ptPlace (diskParamPt Q m) = Stage2.Place.fin (Stage2.affPtSpectrum x0 y0 hQ0) := by
    rw [hpt, Stage2.ptPlace_mkAffPt]
  exact ⟨xPS, yPS, hQ0, hx0_eq, hy0_eq, hQ_ps, haffX, haffY, hdy, hdx, hω2_0, hpt, hpl⟩

/-- At any affine ramified point (`qfDx x0 y0 1 = 0`), `yPS - C y0` has exact order `2`
(`coeff 1 yPS = 0`, `coeff 2 yPS ≠ 0`) and `coeff 1 xPS ≠ 0`. -/
theorem ptLaurentEmb_dy_order_at_ramified {x0 y0 : ℚ_[7]}
    {xPS yPS ω2 : PowerSeries ℚ_[7]}
    (hx0 : PowerSeries.coeff 0 xPS = x0) (hy0 : PowerSeries.coeff 0 yPS = y0)
    (hQ0 : qfPoly x0 y0 1 = 0) (hDx0 : qfDx x0 y0 1 = 0)
    (hdy : psDeriv yPS = -ω2 * qfDx xPS yPS 1)
    (hdx : psDeriv xPS = ω2 * qfDy xPS yPS 1)
    (hω2_0 : PowerSeries.coeff 0 ω2 ≠ 0) :
    PowerSeries.coeff 1 xPS ≠ 0 ∧
    PowerSeries.coeff 1 yPS = 0 ∧
    PowerSeries.coeff 2 yPS ≠ 0 := by
  have hx0' : PowerSeries.constantCoeff xPS = x0 :=
    (congrFun PowerSeries.coeff_zero_eq_constantCoeff xPS).symm.trans hx0
  have hy0' : PowerSeries.constantCoeff yPS = y0 :=
    (congrFun PowerSeries.coeff_zero_eq_constantCoeff yPS).symm.trans hy0
  have hDx_c0 : PowerSeries.coeff 0 (qfDx xPS yPS 1) = 0 := by
    rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff]; unfold qfDx
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hx0', hy0']
    exact hDx0
  have hDy_c0 : PowerSeries.coeff 0 (qfDy xPS yPS 1) = qfDy x0 y0 1 := by
    rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff]; unfold qfDy
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat, hx0', hy0']
  have hx1_eq : PowerSeries.coeff 1 xPS = PowerSeries.coeff 0 ω2 * qfDy x0 y0 1 := by
    have h := congrArg (PowerSeries.coeff 0) hdx
    rw [coeff_psDeriv, Nat.cast_one, one_mul, ps_coeff_mul_eq_sum, Finset.sum_range_one,
      Nat.sub_zero, hDy_c0] at h
    exact h
  have hx1_ne : PowerSeries.coeff 1 xPS ≠ 0 := by
    rw [hx1_eq]; exact mul_ne_zero hω2_0 (qfDy_ne_zero_of_qfDx_eq_zero hQ0 hDx0)
  have hy1_eq : PowerSeries.coeff 1 yPS = 0 := by
    have h := congrArg (PowerSeries.coeff 0) hdy
    rw [coeff_psDeriv, Nat.cast_one, one_mul, ps_coeff_mul_eq_sum, Finset.sum_range_one,
      Nat.sub_zero, hDx_c0, mul_zero] at h
    exact h
  have hDx_der0 : PowerSeries.coeff 0 (psDeriv (qfDx xPS yPS 1)) =
      (6 * x0 - 2 * (y0 ^ 2 + 3)) * PowerSeries.coeff 1 xPS := by
    have hd : psDeriv (qfDx xPS yPS 1) =
        (6 * xPS - 2 * (yPS ^ 2 + 3)) * psDeriv xPS +
        (-4 * xPS * yPS + 3 * yPS ^ 2 + 2) * psDeriv yPS := by
      unfold qfDx
      simp only [psDeriv_add, psDeriv_sub, psDeriv_mul, psDeriv_pow, psDeriv_one,
        show psDeriv (2 : PowerSeries ℚ_[7]) = 0 from by rw [← map_ofNat PowerSeries.C 2]; exact psDeriv_C 2,
        show psDeriv (3 : PowerSeries ℚ_[7]) = 0 from by rw [← map_ofNat PowerSeries.C 3]; exact psDeriv_C 3,
        show psDeriv (6 : PowerSeries ℚ_[7]) = 0 from by rw [← map_ofNat PowerSeries.C 6]; exact psDeriv_C 6,
        map_natCast]
      ring
    have hdx0 : PowerSeries.constantCoeff (psDeriv xPS) = PowerSeries.coeff 1 xPS := by
      rw [← congrFun PowerSeries.coeff_zero_eq_constantCoeff, coeff_psDeriv, Nat.cast_one, one_mul]
    have hdy0 : PowerSeries.constantCoeff (psDeriv yPS) = 0 := by
      rw [← congrFun PowerSeries.coeff_zero_eq_constantCoeff, coeff_psDeriv, Nat.cast_one, one_mul, hy1_eq]
    rw [hd, congrFun PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hx0', hy0',
      hdx0, hdy0, mul_zero, add_zero]
  have h2y2 : (2 : ℚ_[7]) * PowerSeries.coeff 2 yPS =
      -PowerSeries.coeff 0 ω2 * ((6 * x0 - 2 * (y0 ^ 2 + 3)) * PowerSeries.coeff 1 xPS) := by
    have h := congrArg (PowerSeries.coeff 1) hdy
    rw [coeff_psDeriv, show (1 + 1 : ℕ) = 2 from rfl, Nat.cast_ofNat,
      ps_coeff_mul_eq_sum, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_zero, Nat.sub_self, map_neg, hDx_c0, mul_zero, add_zero] at h
    have hDx1 : PowerSeries.coeff 1 (qfDx xPS yPS 1) = PowerSeries.coeff 0 (psDeriv (qfDx xPS yPS 1)) := by
      rw [coeff_psDeriv, Nat.cast_one, one_mul]
    rw [hDx1, hDx_der0] at h
    exact h
  have hy2_ne : PowerSeries.coeff 2 yPS ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2y2
    have hne : -PowerSeries.coeff 0 ω2 * ((6 * x0 - 2 * (y0 ^ 2 + 3)) * PowerSeries.coeff 1 xPS) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hω2_0) (mul_ne_zero (qfDxx_ne_zero_of_qfDx_eq_zero hQ0 hDx0) hx1_ne)
    exact hne h2y2.symm
  exact ⟨hx1_ne, hy1_eq, hy2_ne⟩

/-! ## Section 2: Formal Power Series Hensel Lifting and Composition Solver -/

private lemma coeff_mul_eq_zero_of_high_order {K : Type*} [CommRing K]
    (f g : PowerSeries K) (m : ℕ)
    (hf : ∀ i < m, PowerSeries.coeff i f = 0)
    (hg : ∀ j ≤ 0, PowerSeries.coeff j g = 0) :
    ∀ n ≤ m, PowerSeries.coeff n (f * g) = 0 := by
  intro n hn
  rw [ps_coeff_mul_eq_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases him : i < m
  · rw [hf i him, zero_mul]
  · have hni : n - i = 0 := by omega
    rw [hni, hg 0 le_rfl, mul_zero]

private lemma coeff_qfPoly_x_perturb {x0 y0 : ℚ_[7]}
    (x1 x2 yPS : PowerSeries ℚ_[7]) (k : ℕ)
    (hx10 : PowerSeries.coeff 0 x1 = x0) (hy0 : PowerSeries.coeff 0 yPS = y0)
    (hagree : ∀ n ≤ k, PowerSeries.coeff n x2 = PowerSeries.coeff n x1) :
    PowerSeries.coeff (k + 1) (qfPoly x2 yPS 1) =
      PowerSeries.coeff (k + 1) (qfPoly x1 yPS 1) +
      qfDx x0 y0 1 * (PowerSeries.coeff (k + 1) x2 - PowerSeries.coeff (k + 1) x1) := by
  let d : PowerSeries ℚ_[7] := x2 - x1
  have hd_lt : ∀ i < k + 1, PowerSeries.coeff i d = 0 := fun i hi => by
    simp only [d, map_sub, hagree i (by omega), sub_self]
  have hd0 : ∀ j ≤ 0, PowerSeries.coeff j d = 0 := fun j hj => hd_lt j (by omega)
  have hdiff : qfPoly x2 yPS 1 - qfPoly x1 yPS 1 =
      qfDx x1 yPS 1 * d + (3 * x1 - (yPS ^ 2 + 3)) * (d * d) + d * (d * d) := by
    have hx2 : x2 = x1 + d := by dsimp only [d]; ring
    rw [hx2]; unfold qfPoly qfDx; ring
  have hd2_le : ∀ n ≤ k + 1, PowerSeries.coeff n (d * d) = 0 :=
    coeff_mul_eq_zero_of_high_order d d (k + 1) hd_lt hd0
  have hterm2 : PowerSeries.coeff (k + 1) ((3 * x1 - (yPS ^ 2 + 3)) * (d * d)) = 0 := by
    rw [ps_coeff_mul_eq_sum]
    apply Finset.sum_eq_zero; intro i hi
    rw [Finset.mem_range] at hi
    rw [hd2_le (k + 1 - i) (by omega), mul_zero]
  have hterm3 : PowerSeries.coeff (k + 1) (d * (d * d)) = 0 := by
    rw [ps_coeff_mul_eq_sum]
    apply Finset.sum_eq_zero; intro i hi
    rw [Finset.mem_range] at hi
    rw [hd2_le (k + 1 - i) (by omega), mul_zero]
  have hterm1 : PowerSeries.coeff (k + 1) (qfDx x1 yPS 1 * d) =
      qfDx x0 y0 1 * PowerSeries.coeff (k + 1) d := by
    rw [ps_coeff_mul_eq_sum, Finset.sum_eq_single 0]
    · rw [Nat.sub_zero]
      congr 1
      have hx10' : PowerSeries.constantCoeff x1 = x0 :=
        (congrFun PowerSeries.coeff_zero_eq_constantCoeff x1).symm.trans hx10
      have hy0' : PowerSeries.constantCoeff yPS = y0 :=
        (congrFun PowerSeries.coeff_zero_eq_constantCoeff yPS).symm.trans hy0
      rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff]; unfold qfDx
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hx10', hy0']
    · intro i hi hi0
      rw [Finset.mem_range] at hi
      rw [hd_lt (k + 1 - i) (by omega), mul_zero]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))
  have hc := congrArg (PowerSeries.coeff (k + 1)) hdiff
  rw [map_sub, map_add, map_add, hterm1, hterm2, hterm3, add_zero, add_zero] at hc
  simp only [d, map_sub] at hc
  linear_combination hc

private lemma coeff_qfPoly_y_perturb {x0 y0 : ℚ_[7]}
    (xPS y1 y2 : PowerSeries ℚ_[7]) (k : ℕ)
    (hx0 : PowerSeries.coeff 0 xPS = x0) (hy10 : PowerSeries.coeff 0 y1 = y0)
    (hagree : ∀ n ≤ k, PowerSeries.coeff n y2 = PowerSeries.coeff n y1) :
    PowerSeries.coeff (k + 1) (qfPoly xPS y2 1) =
      PowerSeries.coeff (k + 1) (qfPoly xPS y1 1) +
      qfDy x0 y0 1 * (PowerSeries.coeff (k + 1) y2 - PowerSeries.coeff (k + 1) y1) := by
  let d : PowerSeries ℚ_[7] := y2 - y1
  have hd_lt : ∀ i < k + 1, PowerSeries.coeff i d = 0 := fun i hi => by
    simp only [d, map_sub, hagree i (by omega), sub_self]
  have hd0 : ∀ j ≤ 0, PowerSeries.coeff j d = 0 := fun j hj => hd_lt j (by omega)
  have hdiff : qfPoly xPS y2 1 - qfPoly xPS y1 1 =
      qfDy xPS y1 1 * d + (-xPS ^ 2 + 3 * xPS * y1 + 1) * (d * d) + xPS * d * (d * d) := by
    have hy2 : y2 = y1 + d := by dsimp only [d]; ring
    rw [hy2]; unfold qfPoly qfDy; ring
  have hd2_le : ∀ n ≤ k + 1, PowerSeries.coeff n (d * d) = 0 :=
    coeff_mul_eq_zero_of_high_order d d (k + 1) hd_lt hd0
  have hterm2 : PowerSeries.coeff (k + 1) ((-xPS ^ 2 + 3 * xPS * y1 + 1) * (d * d)) = 0 := by
    rw [ps_coeff_mul_eq_sum]; apply Finset.sum_eq_zero; intro i hi
    rw [Finset.mem_range] at hi; rw [hd2_le (k + 1 - i) (by omega), mul_zero]
  have hterm3 : PowerSeries.coeff (k + 1) (xPS * d * (d * d)) = 0 := by
    rw [ps_coeff_mul_eq_sum]; apply Finset.sum_eq_zero; intro i hi
    rw [Finset.mem_range] at hi; rw [hd2_le (k + 1 - i) (by omega), mul_zero]
  have hterm1 : PowerSeries.coeff (k + 1) (qfDy xPS y1 1 * d) =
      qfDy x0 y0 1 * PowerSeries.coeff (k + 1) d := by
    rw [ps_coeff_mul_eq_sum, Finset.sum_eq_single 0]
    · rw [Nat.sub_zero]; congr 1
      have hx0' : PowerSeries.constantCoeff xPS = x0 :=
        (congrFun PowerSeries.coeff_zero_eq_constantCoeff xPS).symm.trans hx0
      have hy10' : PowerSeries.constantCoeff y1 = y0 :=
        (congrFun PowerSeries.coeff_zero_eq_constantCoeff y1).symm.trans hy10
      rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff]; unfold qfDy
      simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat, hx0', hy10']
    · intro i hi hi0
      rw [Finset.mem_range] at hi; rw [hd_lt (k + 1 - i) (by omega), mul_zero]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))
  have hc := congrArg (PowerSeries.coeff (k + 1)) hdiff
  rw [map_sub, map_add, map_add, hterm1, hterm2, hterm3, add_zero, add_zero] at hc
  simp only [d, map_sub] at hc
  linear_combination hc

/-- Formal Hensel existence: for any simple root `x0` of `Q(X, y0, 1) = 0` (`Q_X(x0, y0, 1) ≠ 0`),
there exists `xPS ∈ ℚ_[7][[u]]` with `xPS(0) = x0` and `Q(xPS, y0 + u, 1) = 0`. -/
theorem ps_hensel_qf_x (y0 x0 : ℚ_[7]) (hQ0 : qfPoly x0 y0 1 = 0) (hDx0 : qfDx x0 y0 1 ≠ 0) :
    ∃ xPS : PowerSeries ℚ_[7],
      PowerSeries.coeff 0 xPS = x0 ∧
      qfPoly xPS (PowerSeries.C y0 + PowerSeries.X) 1 = 0 := by
  let yPS : PowerSeries ℚ_[7] := PowerSeries.C y0 + PowerSeries.X
  have hy0 : PowerSeries.coeff 0 yPS = y0 := by simp [yPS]
  let invD : ℚ_[7] := (qfDx x0 y0 1)⁻¹
  let a : ℕ → ℚ_[7] := WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    match n with
    | 0 => x0
    | k + 1 =>
      let trunc : PowerSeries ℚ_[7] :=
        PowerSeries.mk fun i => if h : i ≤ k then rec i (Nat.lt_succ_of_le h) else 0
      (-invD) * PowerSeries.coeff (k + 1) (qfPoly trunc yPS 1)
  have ha0 : a 0 = x0 := by simp [a, WellFounded.fix_eq]
  have ha_succ : ∀ k, a (k + 1) =
      (-invD) * PowerSeries.coeff (k + 1)
        (qfPoly (PowerSeries.mk fun i => if i ≤ k then a i else 0) yPS 1) := fun k => by
    change WellFounded.fix _ _ (k + 1) = _
    rw [WellFounded.fix_eq]
    dsimp only
    congr 3
  let xPS : PowerSeries ℚ_[7] := PowerSeries.mk a
  have hx0 : PowerSeries.coeff 0 xPS = x0 := by simp [xPS, ha0]
  refine ⟨xPS, hx0, ?_⟩
  apply PowerSeries.ext; intro n
  rw [map_zero]
  cases n with
  | zero =>
    have hc0 : ∀ f : PowerSeries ℚ_[7], PowerSeries.coeff 0 f = PowerSeries.constantCoeff f :=
      fun f => congrFun PowerSeries.coeff_zero_eq_constantCoeff f
    rw [hc0, Stage2.map_qfPoly, map_one, ← hc0, ← hc0, hx0, hy0]; exact hQ0
  | succ k =>
    let trunc : PowerSeries ℚ_[7] := PowerSeries.mk fun i => if i ≤ k then a i else 0
    have htr0 : PowerSeries.coeff 0 trunc = x0 := by simp [trunc, ha0]
    have htr_k1 : PowerSeries.coeff (k + 1) trunc = 0 := by simp [trunc]
    have hagree : ∀ i ≤ k, PowerSeries.coeff i xPS = PowerSeries.coeff i trunc := fun i hi => by
      simp [xPS, trunc, hi]
    have hp := coeff_qfPoly_x_perturb trunc xPS yPS k htr0 hy0 hagree
    rw [hp, htr_k1, sub_zero, show PowerSeries.coeff (k + 1) xPS = a (k + 1) from by simp [xPS],
      ha_succ k]
    have hmul : qfDx x0 y0 1 * invD = 1 := mul_inv_cancel₀ hDx0
    calc PowerSeries.coeff (k + 1) (qfPoly trunc yPS 1) +
          qfDx x0 y0 1 * (-invD * PowerSeries.coeff (k + 1) (qfPoly trunc yPS 1))
        = (1 - qfDx x0 y0 1 * invD) * PowerSeries.coeff (k + 1) (qfPoly trunc yPS 1) := by ring
      _ = 0 := by rw [hmul, sub_self, zero_mul]

/-- Formal Hensel uniqueness in `x`: if `Q(x1, yPS, 1) = Q(x2, yPS, 1) = 0`, `x1(0) = x2(0) = x0`,
and `Q_X(x0, yPS(0), 1) ≠ 0`, then `x1 = x2`. -/
theorem ps_hensel_unique_x {x0 y0 : ℚ_[7]} {x1 x2 yPS : PowerSeries ℚ_[7]}
    (hx10 : PowerSeries.coeff 0 x1 = x0) (hx20 : PowerSeries.coeff 0 x2 = x0)
    (hy0 : PowerSeries.coeff 0 yPS = y0)
    (hQ1 : qfPoly x1 yPS 1 = 0) (hQ2 : qfPoly x2 yPS 1 = 0)
    (hDx0 : qfDx x0 y0 1 ≠ 0) : x1 = x2 := by
  have hall : ∀ n, PowerSeries.coeff n x2 = PowerSeries.coeff n x1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [hx10, hx20]
      | succ k =>
        have hp := coeff_qfPoly_x_perturb x1 x2 yPS k hx10 hy0 (fun i hi => ih i (Nat.lt_succ_of_le hi))
        rw [hQ1, hQ2, map_zero, zero_add] at hp
        have hsub : PowerSeries.coeff (k + 1) x2 - PowerSeries.coeff (k + 1) x1 = 0 :=
          (mul_eq_zero.mp hp.symm).resolve_left hDx0
        exact sub_eq_zero.mp hsub
  exact PowerSeries.ext fun n => (hall n).symm

/-- Formal Hensel uniqueness in `y`: if `Q(xPS, y1, 1) = Q(xPS, y2, 1) = 0`, `y1(0) = y2(0) = y0`,
and `Q_Y(xPS(0), y0, 1) ≠ 0`, then `y1 = y2`. -/
theorem ps_hensel_unique_y {x0 y0 : ℚ_[7]} {xPS y1 y2 : PowerSeries ℚ_[7]}
    (hx0 : PowerSeries.coeff 0 xPS = x0)
    (hy10 : PowerSeries.coeff 0 y1 = y0) (hy20 : PowerSeries.coeff 0 y2 = y0)
    (hQ1 : qfPoly xPS y1 1 = 0) (hQ2 : qfPoly xPS y2 1 = 0)
    (hDy0 : qfDy x0 y0 1 ≠ 0) : y1 = y2 := by
  have hall : ∀ n, PowerSeries.coeff n y2 = PowerSeries.coeff n y1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => rw [hy10, hy20]
      | succ k =>
        have hp := coeff_qfPoly_y_perturb xPS y1 y2 k hx0 hy10 (fun i hi => ih i (Nat.lt_succ_of_le hi))
        rw [hQ1, hQ2, map_zero, zero_add] at hp
        have hsub : PowerSeries.coeff (k + 1) y2 - PowerSeries.coeff (k + 1) y1 = 0 :=
          (mul_eq_zero.mp hp.symm).resolve_left hDy0
        exact sub_eq_zero.mp hsub
  exact PowerSeries.ext fun n => (hall n).symm

private lemma coeff_pow_agree_of_agree {K : Type*} [CommRing K]
    (σ1 σ2 : PowerSeries K) (k : ℕ)
    (hagree : ∀ n ≤ k, PowerSeries.coeff n σ2 = PowerSeries.coeff n σ1) :
    ∀ j n, n ≤ k → PowerSeries.coeff n (σ2 ^ j) = PowerSeries.coeff n (σ1 ^ j) := by
  intro j
  induction j with
  | zero => intro n _; rfl
  | succ j ih =>
    intro n hn
    rw [pow_succ, pow_succ, ps_coeff_mul_eq_sum, ps_coeff_mul_eq_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi
    rw [ih i (by omega), hagree (n - i) (by omega)]

private lemma coeff_psComp_perturb {K : Type*} [CommRing K]
    (x1 σ1 σ2 : PowerSeries K) (k : ℕ)
    (hσ10 : PowerSeries.coeff 0 σ1 = 0) (hσ20 : PowerSeries.coeff 0 σ2 = 0)
    (hagree : ∀ n ≤ k, PowerSeries.coeff n σ2 = PowerSeries.coeff n σ1) :
    PowerSeries.coeff (k + 1) (psComp x1 σ2) =
      PowerSeries.coeff (k + 1) (psComp x1 σ1) +
      PowerSeries.coeff 1 x1 * (PowerSeries.coeff (k + 1) σ2 - PowerSeries.coeff (k + 1) σ1) := by
  rw [coeff_psComp, coeff_psComp]
  have hpow_ge2 : ∀ j ≥ 2, PowerSeries.coeff (k + 1) (σ2 ^ j) = PowerSeries.coeff (k + 1) (σ1 ^ j) := by
    intro j hj
    rcases Nat.exists_eq_add_of_le' hj with ⟨r, rfl⟩
    rw [show r + 2 = (r + 1) + 1 from rfl, pow_succ σ2, pow_succ σ1,
      ps_coeff_mul_eq_sum, ps_coeff_mul_eq_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      have hz1 : PowerSeries.coeff 0 (σ1 ^ (r + 1)) = 0 := by
        rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
          ← congrFun PowerSeries.coeff_zero_eq_constantCoeff, hσ10, zero_pow (Nat.succ_ne_zero r)]
      have hz2 : PowerSeries.coeff 0 (σ2 ^ (r + 1)) = 0 := by
        rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
          ← congrFun PowerSeries.coeff_zero_eq_constantCoeff, hσ20, zero_pow (Nat.succ_ne_zero r)]
      rw [hz1, hz2, zero_mul, zero_mul]
    · by_cases hik : i = k + 1
      · subst hik; rw [Nat.sub_self, hσ10, hσ20, mul_zero, mul_zero]
      · rw [coeff_pow_agree_of_agree σ1 σ2 k hagree (r + 1) i (by omega),
            hagree (k + 1 - i) (by omega)]
  have hsplit : ∀ σ : PowerSeries K,
      ∑ j ∈ Finset.range (k + 2), PowerSeries.coeff j x1 * PowerSeries.coeff (k + 1) (σ ^ j) =
      PowerSeries.coeff 1 x1 * PowerSeries.coeff (k + 1) σ +
      ∑ j ∈ Finset.Ico 2 (k + 2), PowerSeries.coeff j x1 * PowerSeries.coeff (k + 1) (σ ^ j) := by
    intro σ
    rw [show Finset.range (k + 2) = insert 0 (insert 1 (Finset.Ico 2 (k + 2))) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, pow_one, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      mul_zero, zero_add]
  rw [hsplit σ2, hsplit σ1]
  have hIco : ∑ j ∈ Finset.Ico 2 (k + 2), PowerSeries.coeff j x1 * PowerSeries.coeff (k + 1) (σ2 ^ j) =
      ∑ j ∈ Finset.Ico 2 (k + 2), PowerSeries.coeff j x1 * PowerSeries.coeff (k + 1) (σ1 ^ j) := by
    apply Finset.sum_congr rfl; intro j hj
    rw [Finset.mem_Ico] at hj
    rw [hpow_ge2 j hj.1]
  rw [hIco]; ring

/-- Direct composition solver: given `x1, x2 ∈ ℚ_[7][[t]]` with `x1(0) = x2(0)` and `x1'(0) ≠ 0`,
there exists `σ ∈ ℚ_[7][[t]]` with `σ(0) = 0`, `σ'(0) = x2'(0) / x1'(0)`, and `psComp x1 σ = x2`. -/
theorem ps_solve_comp (x1 x2 : PowerSeries ℚ_[7])
    (hx0 : PowerSeries.coeff 0 x1 = PowerSeries.coeff 0 x2)
    (h1 : PowerSeries.coeff 1 x1 ≠ 0) :
    ∃ σ : PowerSeries ℚ_[7],
      PowerSeries.coeff 0 σ = 0 ∧
      PowerSeries.coeff 1 σ = (PowerSeries.coeff 1 x1)⁻¹ * PowerSeries.coeff 1 x2 ∧
      psComp x1 σ = x2 := by
  let inv1 : ℚ_[7] := (PowerSeries.coeff 1 x1)⁻¹
  let s : ℕ → ℚ_[7] := WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    match n with
    | 0 => 0
    | k + 1 =>
      let trunc : PowerSeries ℚ_[7] :=
        PowerSeries.mk fun i => if h : i ≤ k then rec i (Nat.lt_succ_of_le h) else 0
      inv1 * (PowerSeries.coeff (k + 1) x2 - PowerSeries.coeff (k + 1) (psComp x1 trunc))
  have hs0 : s 0 = 0 := by simp [s, WellFounded.fix_eq]
  have hs_succ : ∀ k, s (k + 1) =
      inv1 * (PowerSeries.coeff (k + 1) x2 -
        PowerSeries.coeff (k + 1) (psComp x1 (PowerSeries.mk fun i => if i ≤ k then s i else 0))) := fun k => by
    change WellFounded.fix _ _ (k + 1) = _
    rw [WellFounded.fix_eq]
    dsimp only
    congr 4
  let σ : PowerSeries ℚ_[7] := PowerSeries.mk s
  have hσ0 : PowerSeries.coeff 0 σ = 0 := by simp [σ, hs0]
  have hσ1 : PowerSeries.coeff 1 σ = inv1 * PowerSeries.coeff 1 x2 := by
    dsimp only [σ]; rw [PowerSeries.coeff_mk, hs_succ 0]
    have htr : (PowerSeries.mk fun i => if i ≤ 0 then s i else 0) = 0 := by
      apply PowerSeries.ext; intro i; simp only [PowerSeries.coeff_mk, map_zero]
      split_ifs with hi
      · have hi0 : i = 0 := Nat.le_zero.mp hi; subst hi0; exact hs0
      · rfl
    rw [htr, coeff_psComp, Finset.sum_range_succ, Finset.sum_range_one]
    simp [PowerSeries.coeff_one]
  refine ⟨σ, hσ0, hσ1, ?_⟩
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
    rw [coeff_psComp, Finset.sum_range_one, pow_zero, PowerSeries.coeff_one]
    simpa using hx0
  | succ k =>
    let trunc : PowerSeries ℚ_[7] := PowerSeries.mk fun i => if i ≤ k then s i else 0
    have htr0 : PowerSeries.coeff 0 trunc = 0 := by simp [trunc, hs0]
    have htr_k1 : PowerSeries.coeff (k + 1) trunc = 0 := by simp [trunc]
    have hagree : ∀ i ≤ k, PowerSeries.coeff i σ = PowerSeries.coeff i trunc := fun i hi => by
      simp [σ, trunc, hi]
    rw [coeff_psComp_perturb x1 trunc σ k htr0 hσ0 hagree, htr_k1, sub_zero,
      show PowerSeries.coeff (k + 1) σ = s (k + 1) from by simp [σ], hs_succ k]
    have hmul : PowerSeries.coeff 1 x1 * inv1 = 1 := mul_inv_cancel₀ h1
    calc PowerSeries.coeff (k + 1) (psComp x1 trunc) +
          PowerSeries.coeff 1 x1 *
            (inv1 * (PowerSeries.coeff (k + 1) x2 - PowerSeries.coeff (k + 1) (psComp x1 trunc)))
        = PowerSeries.coeff (k + 1) (psComp x1 trunc) +
          (PowerSeries.coeff 1 x1 * inv1) *
            (PowerSeries.coeff (k + 1) x2 - PowerSeries.coeff (k + 1) (psComp x1 trunc)) := by ring
      _ = PowerSeries.coeff (k + 1) x2 := by rw [hmul, one_mul]; ring

/-! ## Section 3: Non-Pole & Pole Fiber Residue Matching (`finite_fiber_res_match`) -/

/-- Lift `ratFuncExpandAt y0` to `QfFuncField ℚ_[7] →+* LaurentSeries ℚ_[7]` at a power series root `xPS`. -/
noncomputable def liftExpandAtLinear (y0 : ℚ_[7]) (xPS : PowerSeries ℚ_[7])
    (hQ : qfPoly xPS (PowerSeries.C y0 + PowerSeries.X) 1 = 0) :
    Stage2.QfFuncField ℚ_[7] →+* LaurentSeries ℚ_[7] := by
  refine AdjoinRoot.lift (ratFuncExpandAt y0) (HahnSeries.ofPowerSeries ℤ ℚ_[7] xPS) ?_
  have hmap := map_qfPolyY_ratFunc (ratFuncExpandAt y0)
  dsimp only at hmap
  rw [ratFuncExpandAt_X] at hmap
  have hev : Polynomial.eval₂ (ratFuncExpandAt y0) (HahnSeries.ofPowerSeries ℤ ℚ_[7] xPS)
      (Stage2.qfPolyY_ratFunc ℚ_[7]) =
      Polynomial.eval (HahnSeries.ofPowerSeries ℤ ℚ_[7] xPS)
        ((Stage2.qfPolyY_ratFunc ℚ_[7]).map (ratFuncExpandAt y0)) := by
    rw [Polynomial.eval_map]
  rw [hev, hmap]
  have hQ_L := congrArg (HahnSeries.ofPowerSeries ℤ ℚ_[7]) hQ
  rw [Stage2.map_qfPoly, map_add, ofPS_C, map_one, map_zero] at hQ_L
  have hxL : HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.X : PowerSeries ℚ_[7]) =
      HahnSeries.single (1 : ℤ) (1 : ℚ_[7]) := by
    ext n; cases n with
    | ofNat m =>
      change (HahnSeries.ofPowerSeries ℤ ℚ_[7] PowerSeries.X).coeff (m : ℤ) =
        (HahnSeries.single (1 : ℤ) (1 : ℚ_[7])).coeff (m : ℤ)
      rw [ofPS_coeff_nat, HahnSeries.coeff_single, PowerSeries.coeff_X]
      by_cases hm : m = 1
      · subst hm; simp
      · have hmz : (m : ℤ) ≠ 1 := by omega
        simp [hm, hmz]
    | negSucc m =>
      rw [ofPS_coeff_neg _ (Int.negSucc_lt_zero m), HahnSeries.coeff_single]
      simp [show (Int.negSucc m ≠ (1 : ℤ)) by omega]
  rw [hxL] at hQ_L
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  unfold qfPoly at hQ_L
  linear_combination hQ_L

private lemma liftExpandAtLinear_affRing (y0 : ℚ_[7]) (xPS : PowerSeries ℚ_[7])
    (hQ : qfPoly xPS (PowerSeries.C y0 + PowerSeries.X) 1 = 0) :
    ∃ ιPS : Stage2.QfAffRing ℚ_[7] →+* PowerSeries ℚ_[7],
      ιPS (Stage2.affX ℚ_[7]) = xPS ∧
      ιPS (Stage2.affY ℚ_[7]) = PowerSeries.C y0 + PowerSeries.X ∧
      (∀ p : Polynomial ℚ_[7],
        ιPS (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p) =
          Polynomial.eval₂ PowerSeries.C (PowerSeries.C y0 + PowerSeries.X) p) ∧
      (∀ a : Stage2.QfAffRing ℚ_[7],
        liftExpandAtLinear y0 xPS hQ (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a) =
          HahnSeries.ofPowerSeries ℤ ℚ_[7] (ιPS a)) := by
  let polyPS : Polynomial ℚ_[7] →+* PowerSeries ℚ_[7] :=
    Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C y0 + PowerSeries.X)
  let ιPS : Stage2.QfAffRing ℚ_[7] →+* PowerSeries ℚ_[7] := by
    refine AdjoinRoot.lift polyPS xPS ?_
    have hY : polyPS Polynomial.X = PowerSeries.C y0 + PowerSeries.X := Polynomial.eval₂_X _ _
    unfold Stage2.qfPolyY
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.eval₂_one, Polynomial.eval₂_ofNat,
      map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat, hY]
    unfold qfPoly at hQ; linear_combination hQ
  have hhom : (liftExpandAtLinear y0 xPS hQ).comp (Stage2.affToFuncField ℚ_[7]) =
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp ιPS := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun p => ?_) ?_
    · change liftExpandAtLinear y0 xPS hQ (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p)) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] (ιPS (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p))
      rw [Stage2.affToFuncField_of]
      dsimp only [liftExpandAtLinear, ιPS]
      rw [AdjoinRoot.lift_of, AdjoinRoot.lift_of]
      exact ratFuncExpandAt_poly_eq_ofPS y0 p
    · change liftExpandAtLinear y0 xPS hQ (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.root (Stage2.qfPolyY ℚ_[7]))) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] (ιPS (AdjoinRoot.root (Stage2.qfPolyY ℚ_[7])))
      rw [Stage2.affToFuncField_root]
      dsimp only [liftExpandAtLinear, ιPS]
      rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root]
  refine ⟨ιPS, AdjoinRoot.lift_root _, ?_, fun p => AdjoinRoot.lift_of _, fun a => RingHom.congr_fun hhom a⟩
  change ιPS (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) Polynomial.X) = _
  dsimp only [ιPS]; rw [AdjoinRoot.lift_of]; exact Polynomial.eval₂_X _ _

/-- **Non-pole simple root branch**: if `x0` is a simple root of `Q(X, y0, 1)` and `ord_{(x0,y0)}(H) ≥ 0`,
then `(liftExpandAtLinear y0 xPS hQ (H / Q_X)).coeff (-1) = 0`. -/
theorem nonpole_linear_res_zero (y0 x0 : ℚ_[7]) (xPS : PowerSeries ℚ_[7])
    (hx0 : PowerSeries.coeff 0 xPS = x0)
    (hQ : qfPoly xPS (PowerSeries.C y0 + PowerSeries.X) 1 = 0)
    (hQ0 : qfPoly x0 y0 1 = 0) (hDx0 : qfDx x0 y0 1 ≠ 0)
    (H : Stage2.QfFuncField ℚ_[7])
    (hH_nn : ∀ hH0 : H ≠ 0,
      0 ≤ Stage2.ordAt (Stage2.Place.fin (Stage2.affPtSpectrum x0 y0 hQ0)) (Units.mk0 H hH0)) :
    (liftExpandAtLinear y0 xPS hQ (H / Stage2.Q_X_func ℚ_[7])).coeff (-1) = 0 := by
  obtain ⟨a, b, hb_notMem, hba⟩ :=
    Stage2.exists_denom_notMem_of_ordAt_fin_nonneg (Stage2.affPtSpectrum x0 y0 hQ0) hH_nn
  obtain ⟨ιPS, hιX, hιY, hι_of, hι_aff⟩ := liftExpandAtLinear_affRing y0 xPS hQ
  have hconst_eq : PowerSeries.constantCoeff.comp ιPS = (Stage2.evAffPt x0 y0 hQ0).toRingHom := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun p => ?_) ?_
    · change PowerSeries.constantCoeff (ιPS (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p)) =
        Stage2.evAffPt x0 y0 hQ0 (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p)
      rw [hι_of]
      have h1 : PowerSeries.constantCoeff (Polynomial.eval₂ PowerSeries.C (PowerSeries.C y0 + PowerSeries.X) p) =
          Polynomial.eval y0 p := by
        rw [Polynomial.hom_eval₂]
        have hc : PowerSeries.constantCoeff.comp PowerSeries.C = RingHom.id ℚ_[7] :=
          RingHom.ext fun c => PowerSeries.constantCoeff_C c
        rw [hc, Polynomial.eval₂_id]; simp
      rw [h1]; simp [Stage2.evAffPt]
    · change PowerSeries.constantCoeff (ιPS (Stage2.affX ℚ_[7])) = Stage2.evAffPt x0 y0 hQ0 (Stage2.affX ℚ_[7])
      rw [hιX, ← congrFun PowerSeries.coeff_zero_eq_constantCoeff, hx0, Stage2.evAffPt_affX]
  have hb0 : PowerSeries.constantCoeff (ιPS b) ≠ 0 := by
    have h1 := RingHom.congr_fun hconst_eq b
    change PowerSeries.constantCoeff (ιPS b) = Stage2.evAffPt x0 y0 hQ0 b at h1
    rw [h1]; exact hb_notMem
  have hqx0 : PowerSeries.constantCoeff (ιPS (Stage2.Q_X_aff ℚ_[7])) ≠ 0 := by
    have h1 := RingHom.congr_fun hconst_eq (Stage2.Q_X_aff ℚ_[7])
    change PowerSeries.constantCoeff (ιPS (Stage2.Q_X_aff ℚ_[7])) =
      Stage2.evAffPt x0 y0 hQ0 (Stage2.Q_X_aff ℚ_[7]) at h1
    rw [h1]
    unfold Stage2.Q_X_aff qfDx
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Stage2.evAffPt_affX, Stage2.evAffPt_affY]
    exact hDx0
  have hbu : IsUnit (ιPS b) := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hb0)
  have hqxu : IsUnit (ιPS (Stage2.Q_X_aff ℚ_[7])) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hqx0)
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  have hιH : liftExpandAtLinear y0 xPS hQ (H / Stage2.Q_X_func ℚ_[7]) =
      ofPSQ (ιPS a * hbu.unit⁻¹.1 * hqxu.unit⁻¹.1) := by
    have hmb := congrArg (liftExpandAtLinear y0 xPS hQ) hba
    rw [map_mul, hι_aff b, hι_aff a] at hmb
    have hbinv : ofPSQ (ιPS b) * ofPSQ hbu.unit⁻¹.1 = 1 := by rw [← map_mul, hbu.mul_val_inv, map_one]
    have hqinv : ofPSQ (ιPS (Stage2.Q_X_aff ℚ_[7])) * ofPSQ hqxu.unit⁻¹.1 = 1 := by
      rw [← map_mul, hqxu.mul_val_inv, map_one]
    have hH_eq : liftExpandAtLinear y0 xPS hQ H = ofPSQ (ιPS a * hbu.unit⁻¹.1) := by
      calc liftExpandAtLinear y0 xPS hQ H
          = (ofPSQ (ιPS b) * liftExpandAtLinear y0 xPS hQ H) * ofPSQ hbu.unit⁻¹.1 := by
              rw [mul_right_comm, hbinv, one_mul]
        _ = ofPSQ (ιPS a) * ofPSQ hbu.unit⁻¹.1 := by rw [hmb]
        _ = ofPSQ (ιPS a * hbu.unit⁻¹.1) := (map_mul _ _ _).symm
    have hqx_eq : liftExpandAtLinear y0 xPS hQ (Stage2.Q_X_func ℚ_[7]) =
        ofPSQ (ιPS (Stage2.Q_X_aff ℚ_[7])) := hι_aff (Stage2.Q_X_aff ℚ_[7])
    have hqx_ne : ofPSQ (ιPS (Stage2.Q_X_aff ℚ_[7])) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hqinv; exact zero_ne_one hqinv
    rw [map_div₀, hH_eq, hqx_eq, div_eq_iff hqx_ne, ← map_mul]
    congr 1
    rw [mul_assoc, mul_assoc, mul_comm hqxu.unit⁻¹.1, hqxu.mul_val_inv, mul_one]
  rw [hιH]; exact ofPS_coeff_neg _ (by omega)

/-- **Non-pole quadratic factor branch** (handles BOTH root-free quadratics over `ℚ_[7]` AND
non-pole double roots `(X - x_d)^2` simultaneously via `QuadAlg.euler_trace_div_deriv`!). -/
theorem nonpole_quad_res_zero (y0 : ℚ_[7])
    (aPS bPS cPS : PowerSeries ℚ_[7])
    (hfac : ∀ t : PowerSeries ℚ_[7],
      qfPoly t (PowerSeries.C y0 + PowerSeries.X) 1 = (t - aPS) * (t ^ 2 + bPS * t + cPS))
    (hcop0 : PowerSeries.constantCoeff (aPS ^ 2 + bPS * aPS + cPS) ≠ 0)
    (ι2 : Stage2.QfFuncField ℚ_[7] →+*
      QuadAlg (LaurentSeries ℚ_[7])
        (HahnSeries.ofPowerSeries ℤ ℚ_[7] bPS) (HahnSeries.ofPowerSeries ℤ ℚ_[7] cPS))
    (hι2_of : ∀ q : RatFunc ℚ_[7],
      ι2 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q) = QuadAlg.ofScalar (ratFuncExpandAt y0 q))
    (hι2_root : ι2 (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) = QuadAlg.root)
    (H : Stage2.QfFuncField ℚ_[7])
    (hnonpole :
      ((∀ x : ℚ_[7], x ^ 2 + PowerSeries.constantCoeff bPS * x + PowerSeries.constantCoeff cPS ≠ 0) ∧
       ∀ w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing ℚ_[7]),
         Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 ∈ w.asIdeal →
         (∀ (x : ℚ_[7]) (hQ : qfPoly x y0 1 = 0), w ≠ Stage2.affPtSpectrum x y0 hQ) →
         ∀ hH0 : H ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 H hH0)) ∨
      (∃ (x_d : ℚ_[7]) (hQd : qfPoly x_d y0 1 = 0),
        PowerSeries.constantCoeff bPS = -2 * x_d ∧
        PowerSeries.constantCoeff cPS = x_d ^ 2 ∧
        ∀ hH0 : H ≠ 0,
          0 ≤ Stage2.ordAt (Stage2.Place.fin (Stage2.affPtSpectrum x_d y0 hQd)) (Units.mk0 H hH0))) :
    ((ι2 (H / Stage2.Q_X_func ℚ_[7])).trace).coeff (-1) = 0 := by
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  let yPS : PowerSeries ℚ_[7] := PowerSeries.C y0 + PowerSeries.X
  let polyPS : Polynomial ℚ_[7] →+* PowerSeries ℚ_[7] := Polynomial.eval₂RingHom PowerSeries.C yPS
  -- Step 1: Extract coefficients of `Q(X, yPS, 1) = (X - aPS) * (X^2 + bPS * X + cPS)` to lift `ι2PS`.
  have h0 := hfac 0; have h1 := hfac 1; have hm1 := hfac (-1)
  have h2inv : PowerSeries.C (1 / 2 : ℚ_[7]) * (2 : PowerSeries ℚ_[7]) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
  have hcb : -aPS + bPS = -(yPS ^ 2 + 3) := by
    have hd : qfPoly 1 yPS 1 + qfPoly (-1) yPS 1 - 2 * qfPoly 0 yPS 1 =
        (1 - aPS) * (1 ^ 2 + bPS * 1 + cPS) + (-1 - aPS) * ((-1) ^ 2 + bPS * (-1) + cPS) -
        2 * ((0 - aPS) * (0 ^ 2 + bPS * 0 + cPS)) := by rw [h1, hm1, h0]
    unfold qfPoly at hd
    have h2eq : 2 * (-aPS + bPS) = 2 * (-(yPS ^ 2 + 3)) := by linear_combination -hd
    simpa only [← mul_assoc, h2inv, one_mul] using congrArg (PowerSeries.C (1 / 2 : ℚ_[7]) * ·) h2eq
  have hcc : -aPS * bPS + cPS = yPS ^ 3 + 2 * yPS + 1 := by
    have hd : qfPoly 1 yPS 1 - qfPoly (-1) yPS 1 =
        (1 - aPS) * (1 ^ 2 + bPS * 1 + cPS) - (-1 - aPS) * ((-1) ^ 2 + bPS * (-1) + cPS) := by
      rw [h1, hm1]
    unfold qfPoly at hd
    have h2eq : 2 * (-aPS * bPS + cPS) = 2 * (yPS ^ 3 + 2 * yPS + 1) := by linear_combination -hd
    simpa only [← mul_assoc, h2inv, one_mul] using congrArg (PowerSeries.C (1 / 2 : ℚ_[7]) * ·) h2eq
  have hcd : -aPS * cPS = yPS ^ 2 - 3 * yPS + 1 := by
    unfold qfPoly at h0; linear_combination -h0
  let ι2PS : Stage2.QfAffRing ℚ_[7] →+* QuadAlg (PowerSeries ℚ_[7]) bPS cPS := by
    refine AdjoinRoot.lift ((QuadAlg.ofScalar (b := bPS) (c := cPS)).comp polyPS) QuadAlg.root ?_
    have hY_p : polyPS Polynomial.X = yPS := Polynomial.eval₂_X _ _
    unfold Stage2.qfPolyY
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.eval₂_one, Polynomial.eval₂_ofNat, RingHom.comp_apply,
      map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat, hY_p]
    have hcbQ := congrArg (QuadAlg.ofScalar (b := bPS) (c := cPS)) hcb
    have hccQ := congrArg (QuadAlg.ofScalar (b := bPS) (c := cPS)) hcc
    have hcdQ := congrArg (QuadAlg.ofScalar (b := bPS) (c := cPS)) hcd
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat] at hcbQ hccQ hcdQ
    have hrt := QuadAlg.root_sq (R := PowerSeries ℚ_[7]) (b := bPS) (c := cPS)
    calc _ = (QuadAlg.root - QuadAlg.ofScalar aPS) *
            (QuadAlg.root ^ 2 + QuadAlg.ofScalar bPS * QuadAlg.root + QuadAlg.ofScalar cPS) := by
          linear_combination -QuadAlg.root ^ 2 * hcbQ - QuadAlg.root * hccQ - hcdQ
      _ = 0 := by rw [hrt, mul_zero]
  have hι2_aff_hom : ι2.comp (Stage2.affToFuncField ℚ_[7]) = (QuadAlg.map ofPSQ).comp ι2PS := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun p => ?_) ?_
    · change ι2 (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p)) =
        QuadAlg.map ofPSQ (ι2PS (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p))
      rw [Stage2.affToFuncField_of, hι2_of]
      dsimp only [ι2PS]; rw [AdjoinRoot.lift_of]
      exact QuadAlg.ext (ratFuncExpandAt_poly_eq_ofPS y0 p) (map_zero ofPSQ).symm
    · change ι2 (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.root (Stage2.qfPolyY ℚ_[7]))) =
        QuadAlg.map ofPSQ (ι2PS (AdjoinRoot.root (Stage2.qfPolyY ℚ_[7])))
      rw [Stage2.affToFuncField_root, hι2_root]
      dsimp only [ι2PS]; rw [AdjoinRoot.lift_root]
      exact QuadAlg.ext (map_zero ofPSQ).symm (map_one ofPSQ).symm
  have hι2_aff : ∀ a : Stage2.QfAffRing ℚ_[7],
      ι2 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a) =
        QuadAlg.map ofPSQ (ι2PS a) := fun a => RingHom.congr_fun hι2_aff_hom a
  have hι2PS_X : ι2PS (Stage2.affX ℚ_[7]) = QuadAlg.root := by
    change ι2PS (AdjoinRoot.root (Stage2.qfPolyY ℚ_[7])) = _; dsimp only [ι2PS]; exact AdjoinRoot.lift_root _
  have hι2PS_Y : ι2PS (Stage2.affY ℚ_[7]) = QuadAlg.ofScalar yPS := by
    change ι2PS (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) Polynomial.X) = _
    dsimp only [ι2PS]; rw [AdjoinRoot.lift_of]; simp [polyPS]
  -- Step 2: Obtain `a, b ∈ QfAffRing ℚ_[7]` with `algebraMap b * H = algebraMap a` and `IsUnit (ι2PS b)`!
  have hab_u : ∃ a b : Stage2.QfAffRing ℚ_[7],
      IsUnit (ι2PS b) ∧
      algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) b * H =
        algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a := by
    let b0 : ℚ_[7] := PowerSeries.constantCoeff bPS
    let c0 : ℚ_[7] := PowerSeries.constantCoeff cPS
    let ev0 : Stage2.QfAffRing ℚ_[7] →+* QuadAlg ℚ_[7] b0 c0 :=
      (QuadAlg.map PowerSeries.constantCoeff).comp ι2PS
    have hev0_X : ev0 (Stage2.affX ℚ_[7]) = QuadAlg.root := by
      dsimp only [ev0]; rw [RingHom.comp_apply, hι2PS_X]
      exact QuadAlg.ext (map_zero _) (map_one _)
    have hev0_Y : ev0 (Stage2.affY ℚ_[7]) = QuadAlg.ofScalar y0 := by
      dsimp only [ev0]; rw [RingHom.comp_apply, hι2PS_Y]
      apply QuadAlg.ext <;> simp [QuadAlg.map, QuadAlg.ofScalar, yPS]
    have hev0_C : ∀ q : ℚ_[7], ev0 (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) q) = QuadAlg.ofScalar q := fun q => by
      change QuadAlg.map PowerSeries.constantCoeff (ι2PS (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.C q))) = _
      dsimp only [ι2PS]; rw [AdjoinRoot.lift_of]
      apply QuadAlg.ext <;> simp [QuadAlg.map, QuadAlg.ofScalar, polyPS]
    rcases hnonpole with ⟨hrootfree, hH_w⟩ | ⟨x_d, hQd, hb0_eq, hc0_eq, hH_d⟩
    · -- Subcase 2a: Root-free quadratic ⇒ `QuadAlg ℚ_[7] b0 c0` is a field ⇒ `wQuad = ker ev0`!
      have hquad_unit : ∀ z : QuadAlg ℚ_[7] b0 c0, z ≠ 0 → IsUnit z := fun z hz => by
        refine QuadAlg.isUnit_of_isUnit_norm z (isUnit_iff_ne_zero.mpr ?_)
        by_cases h1 : z.r1 = 0
        · have h0 : z.r0 ≠ 0 := fun h0 => hz (QuadAlg.ext h0 h1)
          simp [QuadAlg.norm, h1, h0]
        · have hq := hrootfree (-z.r0 / z.r1)
          have hnorm : z.norm = z.r1 ^ 2 * ((-z.r0 / z.r1) ^ 2 + b0 * (-z.r0 / z.r1) + c0) := by
            simp only [QuadAlg.norm]; field_simp [h1]; ring
          rw [hnorm]; exact mul_ne_zero (pow_ne_zero 2 h1) hq
      have hev0_surj : Function.Surjective ev0 := fun ⟨r0, r1⟩ => by
        refine ⟨algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) r0 +
          algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) r1 * Stage2.affX ℚ_[7], ?_⟩
        rw [map_add, map_mul, hev0_C, hev0_C, hev0_X]
        apply QuadAlg.ext <;> simp [QuadAlg.ofScalar, QuadAlg.root]
      have hker_prime : (RingHom.ker ev0).IsPrime := by
        refine ⟨fun h1 => ?_, fun {x y} hxy => ?_⟩
        · have h0 : (1 : QuadAlg ℚ_[7] b0 c0) = 0 := by
            have hm : (1 : Stage2.QfAffRing ℚ_[7]) ∈ RingHom.ker ev0 := by rw [h1]; trivial
            rw [RingHom.mem_ker, map_one] at hm; exact hm
          exact one_ne_zero (congrArg QuadAlg.r0 h0)
        · rw [RingHom.mem_ker, map_mul] at hxy
          by_cases hx : ev0 x = 0
          · exact Or.inl hx
          · right; rw [RingHom.mem_ker]
            rcases hquad_unit (ev0 x) hx with ⟨u, hu⟩
            have h2 := congrArg (u⁻¹.1 * ·) hxy
            rw [mul_zero, ← mul_assoc, ← hu, Units.inv_mul, one_mul] at h2; exact h2
      have hY_mem : Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 ∈ RingHom.ker ev0 := by
        rw [RingHom.mem_ker, map_sub, hev0_Y, hev0_C, sub_self]
      have hker_ne_bot : RingHom.ker ev0 ≠ ⊥ := fun hbot => by
        have h0 : Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 = 0 := by
          rw [← Ideal.mem_bot, ← hbot]; exact hY_mem
        have h1 : AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) (Polynomial.X - Polynomial.C y0) = 0 := by
          rw [map_sub]; exact h0
        have h2 := congrArg (Stage2.affToFuncField ℚ_[7]) h1
        rw [Stage2.affToFuncField_of, map_zero] at h2
        have h3 : (Polynomial.X - Polynomial.C y0 : Polynomial ℚ_[7]) = 0 :=
          IsFractionRing.injective (Polynomial ℚ_[7]) (RatFunc ℚ_[7])
            (((AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])).injective
              (h2.trans (map_zero _).symm)).trans (map_zero _).symm)
        have h4 := congrArg (fun p : Polynomial ℚ_[7] => p.coeff 1) h3
        simp [Polynomial.coeff_X] at h4
      let wQuad : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing ℚ_[7]) :=
        ⟨RingHom.ker ev0, hker_prime, hker_ne_bot⟩
      have hw_ne : ∀ (x : ℚ_[7]) (hQ : qfPoly x y0 1 = 0), wQuad ≠ Stage2.affPtSpectrum x y0 hQ := by
        intro x hQ heq
        have hmem : Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x ∈
            (Stage2.affPtSpectrum x y0 hQ).asIdeal := by
          change Stage2.evAffPt x y0 hQ (Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x) = 0
          rw [map_sub, Stage2.evAffPt_affX, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        rw [← heq] at hmem
        change ev0 (Stage2.affX ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) x) = 0 at hmem
        rw [map_sub, hev0_X, hev0_C] at hmem
        have hr1 := congrArg QuadAlg.r1 hmem
        simp [QuadAlg.root, QuadAlg.ofScalar] at hr1
      obtain ⟨a, b, hb_notMem, hba⟩ :=
        Stage2.exists_denom_notMem_of_ordAt_fin_nonneg wQuad (hH_w wQuad hY_mem hw_ne)
      have hbu : IsUnit (ι2PS b) := by
        refine QuadAlg.isUnit_of_isUnit_norm (ι2PS b) ?_
        rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
        have hnorm0 : PowerSeries.constantCoeff (ι2PS b).norm = (ev0 b).norm := by
          simp only [QuadAlg.norm, ev0, RingHom.comp_apply, QuadAlg.map,
            RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            map_add, map_sub, map_mul, map_pow]; rfl
        rw [hnorm0]
        rcases hquad_unit (ev0 b) hb_notMem with ⟨u, hu⟩
        intro hn0
        have hm := QuadAlg.mul_conj (ev0 b)
        rw [hn0, map_zero, ← hu] at hm
        have hmc := congrArg (u⁻¹.1 * ·) hm
        rw [mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at hmc
        have hconj0 : QuadAlg.conj (ev0 b) = 0 := by rwa [← hu]
        have hr1 : (ev0 b).r1 = 0 := neg_eq_zero.mp (congrArg QuadAlg.r1 hconj0)
        have hr0 : (ev0 b).r0 = 0 := by
          have h := congrArg QuadAlg.r0 hconj0
          simp only [QuadAlg.conj, QuadAlg.zero_r0, hr1, mul_zero, sub_zero] at h; exact h
        exact hb_notMem (QuadAlg.ext hr0 hr1)
      exact ⟨a, b, hbu, hba⟩
    · -- Subcase 2b: Double root `x_d` (`b0 = -2*x_d`, `c0 = x_d^2`) ⇒ `norm(ev0 b) = (evAffPt x_d y0 b)^2 ≠ 0`!
      obtain ⟨a, b, hb_notMem, hba⟩ :=
        Stage2.exists_denom_notMem_of_ordAt_fin_nonneg (Stage2.affPtSpectrum x_d y0 hQd) hH_d
      have hxd_rt : x_d ^ 2 + b0 * x_d + c0 = 0 := by
        dsimp only [b0, c0]; rw [hb0_eq, hc0_eq]; ring
      have hev_eq : (QuadAlg.evalAt x_d hxd_rt).comp ev0 = (Stage2.evAffPt x_d y0 hQd).toRingHom := by
        refine AdjoinRoot.ringHom_ext (RingHom.ext fun p => ?_) ?_
        · change QuadAlg.evalAt x_d hxd_rt (ev0 (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p)) =
            Stage2.evAffPt x_d y0 hQd (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p)
          have hp0 : ev0 (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) p) = QuadAlg.ofScalar (Polynomial.eval y0 p) := by
            dsimp only [ev0, ι2PS]; rw [RingHom.comp_apply, AdjoinRoot.lift_of]
            apply QuadAlg.ext
            · simp only [QuadAlg.map, QuadAlg.ofScalar, RingHom.comp_apply, RingHom.coe_mk,
                MonoidHom.coe_mk, OneHom.coe_mk, polyPS, Polynomial.coe_eval₂RingHom]
              rw [Polynomial.hom_eval₂]
              have hc : PowerSeries.constantCoeff.comp PowerSeries.C = RingHom.id ℚ_[7] :=
                RingHom.ext fun c => PowerSeries.constantCoeff_C c
              rw [hc, Polynomial.eval₂_id]; simp [yPS]
            · simp [QuadAlg.map, QuadAlg.ofScalar]
          rw [hp0]; simp [QuadAlg.evalAt, QuadAlg.ofScalar, Stage2.evAffPt]
        · change QuadAlg.evalAt x_d hxd_rt (ev0 (Stage2.affX ℚ_[7])) =
            Stage2.evAffPt x_d y0 hQd (Stage2.affX ℚ_[7])
          rw [hev0_X, Stage2.evAffPt_affX]; simp [QuadAlg.evalAt, QuadAlg.root]
      have hbu : IsUnit (ι2PS b) := by
        refine QuadAlg.isUnit_of_isUnit_norm (ι2PS b) ?_
        rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
        have hnorm0 : PowerSeries.constantCoeff (ι2PS b).norm = (Stage2.evAffPt x_d y0 hQd b) ^ 2 := by
          have h1 := RingHom.congr_fun hev_eq b
          change (ev0 b).r0 + (ev0 b).r1 * x_d = Stage2.evAffPt x_d y0 hQd b at h1
          rw [← h1]
          have h2 : PowerSeries.constantCoeff (ι2PS b).norm = (ev0 b).norm := by
            simp only [QuadAlg.norm, ev0, RingHom.comp_apply, QuadAlg.map,
              RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              map_add, map_sub, map_mul, map_pow]; rfl
          rw [h2]; simp only [QuadAlg.norm]
          linear_combination -(ev0 b).r0 * (ev0 b).r1 * hb0_eq + (ev0 b).r1 ^ 2 * hc0_eq
        rw [hnorm0]; exact pow_ne_zero 2 hb_notMem
      exact ⟨a, b, hbu, hba⟩
  -- Step 3: Apply `QuadAlg.euler_trace_div_deriv`!
  rcases hab_u with ⟨a, b, hbu, hba⟩
  have hcop_qu : IsUnit (QuadAlg.root - QuadAlg.ofScalar aPS : QuadAlg (PowerSeries ℚ_[7]) bPS cPS) := by
    refine QuadAlg.isUnit_of_isUnit_norm _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    have hnorm : QuadAlg.norm (QuadAlg.root - QuadAlg.ofScalar aPS : QuadAlg (PowerSeries ℚ_[7]) bPS cPS) =
        aPS ^ 2 + bPS * aPS + cPS := by
      simp [QuadAlg.norm, QuadAlg.root, QuadAlg.ofScalar]
    rw [hnorm]; exact hcop0
  have hQX_ι2 : ι2 (Stage2.Q_X_func ℚ_[7]) =
      QuadAlg.map ofPSQ (QuadAlg.root - QuadAlg.ofScalar aPS) *
        (⟨ofPSQ bPS, 2⟩ : QuadAlg (LaurentSeries ℚ_[7]) (ofPSQ bPS) (ofPSQ cPS)) := by
    have hqx_aff : Stage2.Q_X_func ℚ_[7] =
        algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.Q_X_aff ℚ_[7]) := rfl
    rw [hqx_aff, hι2_aff]
    have hqx_PS : ι2PS (Stage2.Q_X_aff ℚ_[7]) =
        (QuadAlg.root - QuadAlg.ofScalar aPS) * (⟨bPS, 2⟩ : QuadAlg (PowerSeries ℚ_[7]) bPS cPS) := by
      unfold Stage2.Q_X_aff qfDx
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hι2PS_X, hι2PS_Y]
      have hcbQ := congrArg (QuadAlg.ofScalar (b := bPS) (c := cPS)) hcb
      have hccQ := congrArg (QuadAlg.ofScalar (b := bPS) (c := cPS)) hcc
      have h2 : (2 : QuadAlg (PowerSeries ℚ_[7]) bPS cPS) = QuadAlg.ofScalar 2 :=
        (map_ofNat QuadAlg.ofScalar 2).symm
      have hrt := QuadAlg.root_sq (R := PowerSeries ℚ_[7]) (b := bPS) (c := cPS)
      calc _ = (QuadAlg.root ^ 2 + QuadAlg.ofScalar bPS * QuadAlg.root + QuadAlg.ofScalar cPS) +
            (QuadAlg.root - QuadAlg.ofScalar aPS) * (2 * QuadAlg.root + QuadAlg.ofScalar bPS) := by
              simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat] at hcbQ hccQ
              linear_combination -2 * QuadAlg.root * hcbQ - hccQ
        _ = (QuadAlg.root - QuadAlg.ofScalar aPS) * (2 * QuadAlg.root + QuadAlg.ofScalar bPS) := by
              rw [hrt, zero_add]
        _ = (QuadAlg.root - QuadAlg.ofScalar aPS) * ⟨bPS, 2⟩ := by
              congr 1; rw [h2]; apply QuadAlg.ext <;> simp [QuadAlg.root, QuadAlg.ofScalar]
    rw [hqx_PS, map_mul]; congr 1
    exact QuadAlg.ext rfl (map_ofNat ofPSQ 2)
  have hΔL_ne : (ofPSQ bPS) ^ 2 - 4 * ofPSQ cPS ≠ 0 := fun h0 =>
    quad_disc_ne_zero_of_factor_qfPoly y0 aPS bPS cPS hfac
      (ofPS_injective (by simpa [map_sub, map_pow, map_mul, map_ofNat] using h0))
  let zPS : QuadAlg (PowerSeries ℚ_[7]) bPS cPS := ι2PS a * hbu.unit⁻¹.1 * hcop_qu.unit⁻¹.1
  let invDeriv : QuadAlg (LaurentSeries ℚ_[7]) (ofPSQ bPS) (ofPSQ cPS) :=
    ⟨ofPSQ bPS / ((ofPSQ bPS) ^ 2 - 4 * ofPSQ cPS), 2 / ((ofPSQ bPS) ^ 2 - 4 * ofPSQ cPS)⟩
  have hinvD := QuadAlg.euler_trace_div_deriv hΔL_ne (QuadAlg.map ofPSQ zPS)
  have hmb := congrArg ι2 hba
  rw [map_mul, hι2_aff b, hι2_aff a] at hmb
  have hbinvL := congrArg (QuadAlg.map ofPSQ) hbu.mul_val_inv
  rw [map_mul, map_one] at hbinvL
  have hcopL := congrArg (QuadAlg.map ofPSQ) hcop_qu.mul_val_inv
  rw [map_mul, map_one] at hcopL
  have hι2_H : ι2 H = QuadAlg.map ofPSQ (zPS * (QuadAlg.root - QuadAlg.ofScalar aPS)) := by
    have hstep := congrArg (· * QuadAlg.map ofPSQ hbu.unit⁻¹.1) hmb
    rw [mul_right_comm, hbinvL, one_mul, ← map_mul] at hstep
    rw [hstep]; refine congrArg (QuadAlg.map ofPSQ) ?_
    dsimp only [zPS]
    calc ι2PS a * hbu.unit⁻¹.1
        = ι2PS a * hbu.unit⁻¹.1 * ((QuadAlg.root - QuadAlg.ofScalar aPS) * hcop_qu.unit⁻¹.1) := by
            rw [hcop_qu.mul_val_inv, mul_one]
      _ = _ := by ring
  have hQX_inv : ι2 (Stage2.Q_X_func ℚ_[7]) * (QuadAlg.map ofPSQ hcop_qu.unit⁻¹.1 * invDeriv) = 1 := by
    rw [hQX_ι2]
    calc _ = (QuadAlg.map ofPSQ (QuadAlg.root - QuadAlg.ofScalar aPS) * QuadAlg.map ofPSQ hcop_qu.unit⁻¹.1) *
            (⟨ofPSQ bPS, 2⟩ * invDeriv) := by ring
      _ = 1 := by rw [hcopL, hinvD.1, mul_one]
  have hι2_H_eq : ι2 (H / Stage2.Q_X_func ℚ_[7]) * ι2 (Stage2.Q_X_func ℚ_[7]) = ι2 H := by
    rw [← map_mul, div_mul_cancel₀ _ (Stage2.Q_X_func_ne_zero ℚ_[7])]
  have hι2_HQX : ι2 (H / Stage2.Q_X_func ℚ_[7]) = QuadAlg.map ofPSQ zPS * invDeriv := by
    calc ι2 (H / Stage2.Q_X_func ℚ_[7])
        = ι2 (H / Stage2.Q_X_func ℚ_[7]) * (ι2 (Stage2.Q_X_func ℚ_[7]) *
            (QuadAlg.map ofPSQ hcop_qu.unit⁻¹.1 * invDeriv)) := by rw [hQX_inv, mul_one]
      _ = (ι2 (H / Stage2.Q_X_func ℚ_[7]) * ι2 (Stage2.Q_X_func ℚ_[7])) *
            (QuadAlg.map ofPSQ hcop_qu.unit⁻¹.1 * invDeriv) := (mul_assoc _ _ _).symm
      _ = QuadAlg.map ofPSQ (zPS * (QuadAlg.root - QuadAlg.ofScalar aPS)) *
            QuadAlg.map ofPSQ hcop_qu.unit⁻¹.1 * invDeriv := by rw [hι2_H_eq, hι2_H, ← mul_assoc]
      _ = QuadAlg.map ofPSQ zPS * invDeriv := by
            rw [← map_mul, mul_assoc, hcop_qu.mul_val_inv, mul_one]
  rw [hι2_HQX, hinvD.2]
  exact ofPS_coeff_neg zPS.r1 (by omega)


end BdmtvSplitCartan13.Stage4

end MergedPart0

section MergedPart1

/-!
# Stage 4 Local Height GRT: Pole Matching and Unified Finite-`y0` Fiber Trace Matching
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical

private lemma liftExpandAtLinear_of (y0 : ℚ_[7]) (xPS : PowerSeries ℚ_[7])
    (hQ : qfPoly xPS (PowerSeries.C y0 + PowerSeries.X) 1 = 0) (q : RatFunc ℚ_[7]) :
    liftExpandAtLinear y0 xPS hQ (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q) =
      ratFuncExpandAt y0 q :=
  AdjoinRoot.lift_of _

private lemma liftExpandAtLinear_root (y0 : ℚ_[7]) (xPS : PowerSeries ℚ_[7])
    (hQ : qfPoly xPS (PowerSeries.C y0 + PowerSeries.X) 1 = 0) :
    liftExpandAtLinear y0 xPS hQ (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] xPS :=
  AdjoinRoot.lift_root _

private lemma psComp_qfPoly {x y φ : PowerSeries ℚ_[7]} (hφ0 : PowerSeries.coeff 0 φ = 0) :
    psComp (qfPoly x y 1) φ = qfPoly (psComp x φ) (psComp y φ) 1 := by
  have h1 : psComp (1 : PowerSeries ℚ_[7]) φ = 1 := by
    rw [← map_one PowerSeries.C, psComp_C, map_one]
  have h2 : psComp (2 : PowerSeries ℚ_[7]) φ = 2 := by
    rw [← map_ofNat PowerSeries.C 2, psComp_C, map_ofNat]
  have h3 : psComp (3 : PowerSeries ℚ_[7]) φ = 3 := by
    rw [← map_ofNat PowerSeries.C 3, psComp_C, map_ofNat]
  unfold qfPoly
  have hsub : ∀ f g : PowerSeries ℚ_[7], psComp (f - g) φ = psComp f φ - psComp g φ := fun f g => by
    have h := psComp_add (f - g) g φ
    rw [sub_add_cancel] at h; linear_combination -h
  simp only [psComp_add, hsub, psComp_mul hφ0, psComp_pow hφ0, h1, h2, h3]

private lemma laurentComp_comp_ratFuncExpandAt (y0 : ℚ_[7]) (Q : Disk11) (m : ℤ_[7])
    (yPS : PowerSeries ℚ_[7]) (hy0 : PowerSeries.coeff 0 yPS = y0)
    (haffY : ptLaurentEmb Q m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] yPS)
    (hφ_ne : yPS - PowerSeries.C y0 ≠ 0) :
    let φ : PowerSeries ℚ_[7] := yPS - PowerSeries.C y0
    have hφ0 : PowerSeries.coeff 0 φ = 0 := by rw [map_sub, hy0, PowerSeries.coeff_zero_C, sub_self]
    ∀ q : RatFunc ℚ_[7],
      ptLaurentEmb Q m (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q) =
        laurentComp φ hφ0 hφ_ne (ratFuncExpandAt y0 q) := by
  intro φ hφ0
  have hpoly : ∀ p : Polynomial ℚ_[7],
      ptLaurentEmb Q m (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p)) =
        laurentComp φ hφ0 hφ_ne (ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp only [map_add, ih1, ih2]
    | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp only [map_mul, map_pow]
      have hC : ptLaurentEmb Q m (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
            (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C a))) =
          laurentComp φ hφ0 hφ_ne (ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C a))) := by
        rw [ratFuncExpandAt_C, laurentComp_C]
        unfold ptLaurentEmb; dsimp only
        rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]
        exact Polynomial.eval₂_C _ _
      have hX : ptLaurentEmb Q m (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
            (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X)) =
          laurentComp φ hφ0 hφ_ne (ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X)) := by
        rw [ratFuncExpandAt_X, map_add, laurentComp_C, laurentComp_single_one]
        have h1 : AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
            (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X) =
            algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]) :=
          (Stage2.affToFuncField_of ℚ_[7] Polynomial.X).symm
        rw [h1, haffY]; simp [φ]
      rw [hC, hX]
  intro q
  rcases IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℚ_[7])) q with ⟨⟨p, s⟩, rfl⟩
  dsimp only
  rw [IsFractionRing.mk'_eq_div (A := Polynomial ℚ_[7]) (K := RatFunc ℚ_[7]) s,
    map_div₀, map_div₀, map_div₀, map_div₀, hpoly p, hpoly s.1]

/-- **Pole simple root branch (`e = 1`)**: at an affine disk point `(Q, m)` centered at `(x0, y0)`
with `Q_X(x0, y0, 1) ≠ 0`, `(liftExpandAtLinear y0 x_hen hQ (H / Q_X)).coeff (-1) =
-(ptLaurentEmb Q m H * ofPSQ ω2).coeff (-1)`. -/
theorem pole_linear_res_match (Q : Disk11) (m : ℤ_[7])
    (hz0 : evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS ≠ 0)
    (x0 y0 : ℚ_[7])
    (hx0_def : x0 = (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).xPS : ℚ_[7]) /
      (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS : ℚ_[7]))
    (hy0_def : y0 = (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).yPS : ℚ_[7]) /
      (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS : ℚ_[7]))
    (x_hen : PowerSeries ℚ_[7]) (hx_hen0 : PowerSeries.coeff 0 x_hen = x0)
    (hQ_hen : qfPoly x_hen (PowerSeries.C y0 + PowerSeries.X) 1 = 0)
    (hDx0 : qfDx x0 y0 1 ≠ 0) (H : Stage2.QfFuncField ℚ_[7]) :
    (liftExpandAtLinear y0 x_hen hQ_hen (H / Stage2.Q_X_func ℚ_[7])).coeff (-1) =
      -(ptLaurentEmb Q m H *
        HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS 2)))).coeff (-1) := by
  obtain ⟨xPS, yPS, hQ0, hx0_raw, hy0_raw, hQ_ps, haffX, haffY, hdy, _, hω2_0, _, _⟩ :=
    disk_aff_ps_spec Q m hz0
  have hx0 : PowerSeries.coeff 0 xPS = x0 := hx0_raw.trans hx0_def.symm
  have hy0 : PowerSeries.coeff 0 yPS = y0 := hy0_raw.trans hy0_def.symm
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  let ω2 : PowerSeries ℚ_[7] :=
    PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS 2))
  let φ : PowerSeries ℚ_[7] := yPS - PowerSeries.C y0
  have hφ0 : PowerSeries.coeff 0 φ = 0 := by rw [map_sub, hy0, PowerSeries.coeff_zero_C, sub_self]
  have hφ1 : PowerSeries.coeff 1 φ ≠ 0 := by
    have h := congrArg (PowerSeries.coeff 0) hdy
    rw [coeff_psDeriv, Nat.cast_one, one_mul, ps_coeff_mul_eq_sum, Finset.sum_range_one,
      Nat.sub_zero, map_neg] at h
    have hDx_c0 : PowerSeries.coeff 0 (qfDx xPS yPS 1) = qfDx x0 y0 1 := by
      have hx0' : PowerSeries.constantCoeff xPS = x0 :=
        (congrFun PowerSeries.coeff_zero_eq_constantCoeff xPS).symm.trans hx0
      have hy0' : PowerSeries.constantCoeff yPS = y0 :=
        (congrFun PowerSeries.coeff_zero_eq_constantCoeff yPS).symm.trans hy0
      rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff]; unfold qfDx
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hx0', hy0']
    rw [hDx_c0] at h
    have hφ1_eq : PowerSeries.coeff 1 φ = PowerSeries.coeff 1 yPS := by simp [φ]
    rw [hφ1_eq, h]; exact mul_ne_zero (neg_ne_zero.mpr hω2_0) hDx0
  let uφ : PowerSeries ℚ_[7] := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) φ
  have huφ0 : PowerSeries.coeff 0 uφ ≠ 0 := by simpa [uφ] using hφ1
  have hφ_eq : φ = PowerSeries.X * uφ := by
    apply PowerSeries.ext; intro n
    cases n with
    | zero => simp [hφ0]
    | succ k => simp [uφ, PowerSeries.coeff_succ_X_mul]
  have hφ_ne : φ ≠ 0 := by
    rw [hφ_eq]; exact mul_ne_zero PowerSeries.X_ne_zero (fun h0 => huφ0 (by rw [h0, map_zero]))
  -- Identify `psComp x_hen φ = xPS` via `ps_hensel_unique_x`!
  have hcomp_x : psComp x_hen φ = xPS := by
    have hQ_c := congrArg (fun f => psComp f φ) hQ_hen
    rw [psComp_qfPoly hφ0, psComp_add, psComp_C, psComp_X hφ0] at hQ_c
    have hy_eq : PowerSeries.C y0 + φ = yPS := by dsimp only [φ]; ring
    have hps0 : psComp (0 : PowerSeries ℚ_[7]) φ = 0 := by
      rw [← map_zero PowerSeries.C, psComp_C, map_zero]
    rw [hy_eq, hps0] at hQ_c
    have hc0 : PowerSeries.coeff 0 (psComp x_hen φ) = x0 := by
      rw [coeff_psComp, Finset.sum_range_one, pow_zero, PowerSeries.coeff_one]
      simpa using hx_hen0
    exact ps_hensel_unique_x hc0 hx0 hy0 hQ_c hQ_ps hDx0
  -- Hence `ptLaurentEmb Q m = (laurentComp φ).comp (liftExpandAtLinear y0 x_hen hQ_hen)`!
  have hemb_eq : ptLaurentEmb Q m =
      (laurentComp φ hφ0 hφ_ne).comp (liftExpandAtLinear y0 x_hen hQ_hen) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun q => ?_) ?_
    · change ptLaurentEmb Q m (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q) =
        laurentComp φ hφ0 hφ_ne (liftExpandAtLinear y0 x_hen hQ_hen
          (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q))
      rw [liftExpandAtLinear_of]
      exact laurentComp_comp_ratFuncExpandAt y0 Q m yPS hy0 haffY hφ_ne q
    · change ptLaurentEmb Q m (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) =
        laurentComp φ hφ0 hφ_ne (liftExpandAtLinear y0 x_hen hQ_hen
          (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])))
      rw [liftExpandAtLinear_root, laurentComp_ofPS hφ0 hφ_ne, hcomp_x]
      have hr : AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7]) =
          algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]) :=
        (Stage2.affToFuncField_root ℚ_[7]).symm
      rw [hr, haffX]
  -- Apply `laurent_res_comp` with `e = 1`!
  have hres := laurent_res_comp φ hφ0 1 le_rfl uφ huφ0 (by simpa using hφ_eq)
    (liftExpandAtLinear y0 x_hen hQ_hen (H / Stage2.Q_X_func ℚ_[7]))
  rw [Nat.cast_one, one_mul] at hres
  have hcomp_H : laurentComp φ hφ0 hφ_ne
      (liftExpandAtLinear y0 x_hen hQ_hen (H / Stage2.Q_X_func ℚ_[7])) =
      ptLaurentEmb Q m (H / Stage2.Q_X_func ℚ_[7]) :=
    (RingHom.congr_fun hemb_eq (H / Stage2.Q_X_func ℚ_[7])).symm
  have hdφ : ofPSQ (psDeriv φ) = -ofPSQ ω2 * ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) := by
    have h1 := ptLaurentEmb_omegaPull2_mul_Q_X Q m
    rw [haffY, laurentDeriv_ofPS] at h1
    have h2 : psDeriv φ = psDeriv yPS := by simp [φ, psDeriv_sub, psDeriv_C]
    rw [h2]
    change ofPSQ ω2 * ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) = -ofPSQ (psDeriv yPS) at h1
    linear_combination h1
  have hmul : ptLaurentEmb Q m (H / Stage2.Q_X_func ℚ_[7]) * ofPSQ (psDeriv φ) =
      -(ptLaurentEmb Q m H * ofPSQ ω2) := by
    rw [hdφ, map_div₀]
    have hqx_ne : ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) ≠ 0 := fun h0 =>
      Stage2.Q_X_func_ne_zero ℚ_[7] ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))
    calc ptLaurentEmb Q m H / ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) *
            (-ofPSQ ω2 * ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]))
        = (ptLaurentEmb Q m H / ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) *
            ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7])) * (-ofPSQ ω2) := by ring
      _ = ptLaurentEmb Q m H * (-ofPSQ ω2) := by rw [div_mul_cancel₀ _ hqx_ne]
      _ = -(ptLaurentEmb Q m H * ofPSQ ω2) := by ring
  rw [← hres, hcomp_H, hmul, HahnSeries.coeff_neg]

/-- **Pole ramified double-root branch (`e = 2`)**: at an affine ramified disk point `(Q, m)`
centered at `(x_d, y0)` (`qfDx x_d y0 1 = 0`, double root of `X^2 + b0*X + c0`),
`((ι2 (H / Q_X)).trace).coeff (-1) = -(ptLaurentEmb Q m H * ofPSQ ω2).coeff (-1)`. -/
theorem pole_ramified_quad_res_match (Q : Disk11) (m : ℤ_[7])
    (hz0 : evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS ≠ 0)
    (x_d y0 : ℚ_[7])
    (hxd_def : x_d = (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).xPS : ℚ_[7]) /
      (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS : ℚ_[7]))
    (hy0_def : y0 = (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).yPS : ℚ_[7]) /
      (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS : ℚ_[7]))
    (hDx0 : qfDx x_d y0 1 = 0)
    (aPS bPS cPS : PowerSeries ℚ_[7])
    (hfac : ∀ t : PowerSeries ℚ_[7],
      qfPoly t (PowerSeries.C y0 + PowerSeries.X) 1 = (t - aPS) * (t ^ 2 + bPS * t + cPS))
    (hb0 : PowerSeries.constantCoeff bPS = -2 * x_d)
    (ha0_ne : PowerSeries.constantCoeff aPS ≠ x_d)
    (ι2 : Stage2.QfFuncField ℚ_[7] →+*
      QuadAlg (LaurentSeries ℚ_[7])
        (HahnSeries.ofPowerSeries ℤ ℚ_[7] bPS) (HahnSeries.ofPowerSeries ℤ ℚ_[7] cPS))
    (hι2_of : ∀ q : RatFunc ℚ_[7],
      ι2 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q) = QuadAlg.ofScalar (ratFuncExpandAt y0 q))
    (hι2_root : ι2 (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) = QuadAlg.root)
    (H : Stage2.QfFuncField ℚ_[7]) :
    ((ι2 (H / Stage2.Q_X_func ℚ_[7])).trace).coeff (-1) =
      -(ptLaurentEmb Q m H *
        HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS 2)))).coeff (-1) := by
  subst hxd_def hy0_def
  obtain ⟨xPS, yPS, hQ0, hx0, hy0, hQ_ps, haffX, haffY, hdy, hdx, hω2_0, _, _⟩ :=
    disk_aff_ps_spec Q m hz0
  let x_d := PowerSeries.coeff 0 xPS
  let y0 := PowerSeries.coeff 0 yPS
  have hDx0' : qfDx x_d y0 1 = 0 := by dsimp only [x_d, y0]; rwa [hx0, hy0]
  have hQ0' : qfPoly x_d y0 1 = 0 := by dsimp only [x_d, y0]; rwa [hx0, hy0]
  obtain ⟨hx1_ne, hy1_eq, hy2_ne⟩ :=
    ptLaurentEmb_dy_order_at_ramified rfl rfl hQ0' hDx0' hdy hdx hω2_0
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  let ω2 : PowerSeries ℚ_[7] :=
    PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS 2))
  let φ : PowerSeries ℚ_[7] := yPS - PowerSeries.C y0
  have hφ0 : PowerSeries.coeff 0 φ = 0 := by simp [φ, y0]
  have hφ1 : PowerSeries.coeff 1 φ = 0 := by simp [φ, hy1_eq]
  have hφ2 : PowerSeries.coeff 2 φ ≠ 0 := by simpa [φ, PowerSeries.coeff_C] using hy2_ne
  let uφ : PowerSeries ℚ_[7] := PowerSeries.mk fun n => PowerSeries.coeff (n + 2) φ
  have huφ0 : PowerSeries.coeff 0 uφ ≠ 0 := by simpa [uφ] using hφ2
  have hφ_eq : φ = PowerSeries.X ^ 2 * uφ := by
    apply PowerSeries.ext; intro n
    cases n with
    | zero => simp [hφ0, sq]
    | succ k =>
      cases k with
      | zero => rw [hφ1, sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
      | succ r => simp [uφ, sq, mul_assoc, PowerSeries.coeff_succ_X_mul]
  have hφ_ne : φ ≠ 0 := by
    rw [hφ_eq]; exact mul_ne_zero (pow_ne_zero 2 PowerSeries.X_ne_zero) (fun h0 => huφ0 (by rw [h0, map_zero]))
  -- Show `xPS` is a root of the pulled-back quadratic `X^2 + bφ * X + cφ = 0`!
  let aφ : PowerSeries ℚ_[7] := psComp aPS φ
  let bφ : PowerSeries ℚ_[7] := psComp bPS φ
  let cφ : PowerSeries ℚ_[7] := psComp cPS φ
  have hfac_φ : ∀ t : PowerSeries ℚ_[7], qfPoly t yPS 1 = (t - aφ) * (t ^ 2 + bφ * t + cφ) := by
    -- Pull back the polynomial coefficients of `Q(X, y0 + u, 1) = (X - aPS) * (X^2 + bPS * X + cPS)` via `psComp · φ`!
    have h0 := hfac 0; have h1 := hfac 1; have hm1 := hfac (-1)
    let Y0 : PowerSeries ℚ_[7] := PowerSeries.C y0 + PowerSeries.X
    have h2inv : PowerSeries.C (1 / 2 : ℚ_[7]) * (2 : PowerSeries ℚ_[7]) = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    have hcb : -aPS + bPS = -(Y0 ^ 2 + 3) := by
      have hd : qfPoly 1 Y0 1 + qfPoly (-1) Y0 1 - 2 * qfPoly 0 Y0 1 =
          (1 - aPS) * (1 ^ 2 + bPS * 1 + cPS) + (-1 - aPS) * ((-1) ^ 2 + bPS * (-1) + cPS) -
          2 * ((0 - aPS) * (0 ^ 2 + bPS * 0 + cPS)) := by
        dsimp only [Y0, y0]; rw [hy0, h1, hm1, h0]
      unfold qfPoly at hd
      have h2eq : 2 * (-aPS + bPS) = 2 * (-(Y0 ^ 2 + 3)) := by linear_combination -hd
      simpa only [← mul_assoc, h2inv, one_mul] using congrArg (PowerSeries.C (1 / 2 : ℚ_[7]) * ·) h2eq
    have hcc : -aPS * bPS + cPS = Y0 ^ 3 + 2 * Y0 + 1 := by
      have hd : qfPoly 1 Y0 1 - qfPoly (-1) Y0 1 =
          (1 - aPS) * (1 ^ 2 + bPS * 1 + cPS) - (-1 - aPS) * ((-1) ^ 2 + bPS * (-1) + cPS) := by
        dsimp only [Y0, y0]; rw [hy0, h1, hm1]
      unfold qfPoly at hd
      have h2eq : 2 * (-aPS * bPS + cPS) = 2 * (Y0 ^ 3 + 2 * Y0 + 1) := by linear_combination -hd
      simpa only [← mul_assoc, h2inv, one_mul] using congrArg (PowerSeries.C (1 / 2 : ℚ_[7]) * ·) h2eq
    have hcd : -aPS * cPS = Y0 ^ 2 - 3 * Y0 + 1 := by
      have h0' : qfPoly 0 Y0 1 = (0 - aPS) * (0 ^ 2 + bPS * 0 + cPS) := by dsimp only [Y0, y0]; rw [hy0]; exact h0
      unfold qfPoly at h0'; linear_combination -h0'
    have hcomp_Y0 : psComp Y0 φ = yPS := by
      dsimp only [Y0]; rw [psComp_add, psComp_C, psComp_X hφ0]; dsimp only [φ]; ring
    have hsub : ∀ f g : PowerSeries ℚ_[7], psComp (f - g) φ = psComp f φ - psComp g φ := fun f g => by
      have h := psComp_add (f - g) g φ; rw [sub_add_cancel] at h; linear_combination -h
    have hneg : ∀ f : PowerSeries ℚ_[7], psComp (-f) φ = -psComp f φ := fun f => by
      have h := psComp_add (-f) f φ
      rw [neg_add_cancel, ← map_zero PowerSeries.C, psComp_C, map_zero] at h; linear_combination -h
    have hc1 : psComp (1 : PowerSeries ℚ_[7]) φ = 1 := by rw [← map_one PowerSeries.C, psComp_C, map_one]
    have hc2 : psComp (2 : PowerSeries ℚ_[7]) φ = 2 := by rw [← map_ofNat PowerSeries.C 2, psComp_C, map_ofNat]
    have hc3 : psComp (3 : PowerSeries ℚ_[7]) φ = 3 := by rw [← map_ofNat PowerSeries.C 3, psComp_C, map_ofNat]
    have hcb' := congrArg (fun f => psComp f φ) hcb
    have hcc' := congrArg (fun f => psComp f φ) hcc
    have hcd' := congrArg (fun f => psComp f φ) hcd
    simp only [psComp_add, hsub, hneg, psComp_mul hφ0, psComp_pow hφ0, hcomp_Y0, hc1, hc2, hc3] at hcb' hcc' hcd'
    intro t; unfold qfPoly
    dsimp only [aφ, bφ, cφ]
    linear_combination -t ^ 2 * hcb' - t * hcc' - hcd'
  have hxPS_quad : xPS ^ 2 + bφ * xPS + cφ = 0 := by
    have h := hfac_φ xPS; rw [hQ_ps] at h
    have hxa_ne : xPS - aφ ≠ 0 := by
      intro h0
      have hc := congrArg (PowerSeries.coeff 0) h0
      rw [map_sub, map_zero] at hc
      have haφ0 : PowerSeries.coeff 0 aφ = PowerSeries.constantCoeff aPS := by
        dsimp only [aφ]; rw [coeff_psComp, Finset.sum_range_one, pow_zero, PowerSeries.coeff_one]
        simp [congrFun PowerSeries.coeff_zero_eq_constantCoeff]
      rw [haφ0] at hc
      exact ha0_ne (by rw [← hx0]; linear_combination -hc)
    exact (mul_eq_zero.mp h.symm).resolve_left hxa_ne
  -- Define the conjugate root `xPS2 := -bφ - xPS`, solve `psComp xPS σ = xPS2`, and prove `psComp yPS σ = yPS`!
  let xPS2 : PowerSeries ℚ_[7] := -bφ - xPS
  have hbφ0 : PowerSeries.coeff 0 bφ = -2 * x_d := by
    dsimp only [bφ]; rw [coeff_psComp, Finset.sum_range_one, pow_zero, PowerSeries.coeff_one]
    simp only [↓reduceIte, mul_one, congrFun PowerSeries.coeff_zero_eq_constantCoeff bPS, hb0, ← hx0]; rfl
  have hbφ1 : PowerSeries.coeff 1 bφ = 0 := by
    dsimp only [bφ]; rw [coeff_psComp, Finset.sum_range_succ, Finset.sum_range_one]
    simp [PowerSeries.coeff_one, hφ1]
  have hx2_0 : PowerSeries.coeff 0 xPS2 = x_d := by
    simp only [xPS2, map_sub, map_neg, hbφ0]; dsimp only [x_d]; ring
  have hx2_1 : PowerSeries.coeff 1 xPS2 = -PowerSeries.coeff 1 xPS := by
    simp only [xPS2, map_sub, map_neg, hbφ1, neg_zero, zero_sub]
  obtain ⟨σ, hσ0, hσ1_eq, hcomp_σ⟩ := ps_solve_comp xPS xPS2 (by rw [hx2_0]) hx1_ne
  have hσ1 : PowerSeries.coeff 1 σ = -1 := by
    rw [hσ1_eq, hx2_1, mul_neg, inv_mul_cancel₀ hx1_ne]
  let uσ : PowerSeries ℚ_[7] := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) σ
  have huσ0 : PowerSeries.coeff 0 uσ ≠ 0 := by simp [uσ, hσ1]
  have hσ_eq : σ = PowerSeries.X * uσ := by
    apply PowerSeries.ext; intro n
    cases n with
    | zero => simp [hσ0]
    | succ k => simp [uσ, PowerSeries.coeff_succ_X_mul]
  have hσ_ne : σ ≠ 0 := by
    rw [hσ_eq]; exact mul_ne_zero PowerSeries.X_ne_zero (fun h0 => huσ0 (by rw [h0, map_zero]))
  have hxPS2_quad : xPS2 ^ 2 + bφ * xPS2 + cφ = 0 := by
    dsimp only [xPS2]; linear_combination hxPS_quad
  have hQ_x2_y : qfPoly xPS2 yPS 1 = 0 := by rw [hfac_φ xPS2, hxPS2_quad, mul_zero]
  have hQ_x2_yσ : qfPoly xPS2 (psComp yPS σ) 1 = 0 := by
    have h := congrArg (fun f => psComp f σ) hQ_ps
    rw [psComp_qfPoly hσ0, hcomp_σ, ← map_zero PowerSeries.C, psComp_C, map_zero] at h
    exact h
  have hyσ0 : PowerSeries.coeff 0 (psComp yPS σ) = y0 := by
    rw [coeff_psComp, Finset.sum_range_one, pow_zero, PowerSeries.coeff_one]; simp [y0]
  have hcomp_y : psComp yPS σ = yPS :=
    ps_hensel_unique_y hx2_0 hyσ0 rfl hQ_x2_yσ hQ_x2_y (qfDy_ne_zero_of_qfDx_eq_zero hQ0' hDx0')
  have hcomp_φ : psComp φ σ = φ := by
    have hsub : psComp (yPS - PowerSeries.C y0) σ = psComp yPS σ - psComp (PowerSeries.C y0) σ := by
      have h := psComp_add (yPS - PowerSeries.C y0) (PowerSeries.C y0) σ
      rw [sub_add_cancel] at h; linear_combination -h
    dsimp only [φ]; rw [hsub, hcomp_y, psComp_C]
  -- Compare via `QuadAlg.evalAt` on `QuadAlg (LaurentSeries ℚ_[7]) (laurentComp φ (ofPSQ bPS)) (laurentComp φ (ofPSQ cPS))`!
  let bφL := laurentComp φ hφ0 hφ_ne (ofPSQ bPS)
  let cφL := laurentComp φ hφ0 hφ_ne (ofPSQ cPS)
  have hbφL : bφL = ofPSQ bφ := laurentComp_ofPS hφ0 hφ_ne bPS
  have hcφL : cφL = ofPSQ cφ := laurentComp_ofPS hφ0 hφ_ne cPS
  have hrt1 : ofPSQ xPS ^ 2 + bφL * ofPSQ xPS + cφL = 0 := by
    rw [hbφL, hcφL, ← map_pow, ← map_mul, ← map_add, ← map_add, hxPS_quad, map_zero]
  have hrt2 : ofPSQ xPS2 ^ 2 + bφL * ofPSQ xPS2 + cφL = 0 := by
    rw [hbφL, hcφL, ← map_pow, ← map_mul, ← map_add, ← map_add, hxPS2_quad, map_zero]
  have hsum_rt : ofPSQ xPS + ofPSQ xPS2 = -bφL := by
    rw [hbφL, ← map_add, ← map_neg]; congr 1; dsimp only [xPS2]; ring
  let ev1 : Stage2.QfFuncField ℚ_[7] →+* LaurentSeries ℚ_[7] :=
    (QuadAlg.evalAt (ofPSQ xPS) hrt1).comp ((QuadAlg.map (laurentComp φ hφ0 hφ_ne)).comp ι2)
  let ev2 : Stage2.QfFuncField ℚ_[7] →+* LaurentSeries ℚ_[7] :=
    (QuadAlg.evalAt (ofPSQ xPS2) hrt2).comp ((QuadAlg.map (laurentComp φ hφ0 hφ_ne)).comp ι2)
  have hev1_eq : ev1 = ptLaurentEmb Q m := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun q => ?_) ?_
    · change QuadAlg.evalAt (ofPSQ xPS) hrt1 (QuadAlg.map (laurentComp φ hφ0 hφ_ne)
        (ι2 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q))) =
        ptLaurentEmb Q m (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q)
      rw [hι2_of]
      have h1 : ∀ r : LaurentSeries ℚ_[7],
          QuadAlg.evalAt (ofPSQ xPS) hrt1 (QuadAlg.map (laurentComp φ hφ0 hφ_ne) (QuadAlg.ofScalar r)) =
          laurentComp φ hφ0 hφ_ne r := fun r => by
        simp [QuadAlg.evalAt, QuadAlg.map, QuadAlg.ofScalar]
      rw [h1, ← hy0]
      exact (laurentComp_comp_ratFuncExpandAt y0 Q m yPS rfl haffY hφ_ne q).symm
    · change QuadAlg.evalAt (ofPSQ xPS) hrt1 (QuadAlg.map (laurentComp φ hφ0 hφ_ne)
        (ι2 (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])))) =
        ptLaurentEmb Q m (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7]))
      rw [hι2_root]
      have h1 : QuadAlg.evalAt (ofPSQ xPS) hrt1 (QuadAlg.map (laurentComp φ hφ0 hφ_ne) QuadAlg.root) =
          ofPSQ xPS := by simp [QuadAlg.evalAt, QuadAlg.map, QuadAlg.root]
      rw [h1]
      have hr : AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7]) =
          algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]) :=
        (Stage2.affToFuncField_root ℚ_[7]).symm
      rw [hr, haffX]
  have hev2_eq : ev2 = (laurentComp σ hσ0 hσ_ne).comp (ptLaurentEmb Q m) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun q => ?_) ?_
    · change QuadAlg.evalAt (ofPSQ xPS2) hrt2 (QuadAlg.map (laurentComp φ hφ0 hφ_ne)
        (ι2 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q))) =
        laurentComp σ hσ0 hσ_ne (ptLaurentEmb Q m (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q))
      rw [hι2_of]
      have h1 : ∀ r : LaurentSeries ℚ_[7],
          QuadAlg.evalAt (ofPSQ xPS2) hrt2 (QuadAlg.map (laurentComp φ hφ0 hφ_ne) (QuadAlg.ofScalar r)) =
          laurentComp φ hφ0 hφ_ne r := fun r => by
        simp [QuadAlg.evalAt, QuadAlg.map, QuadAlg.ofScalar]
      rw [h1, ← hy0, laurentComp_comp_ratFuncExpandAt y0 Q m yPS rfl haffY hφ_ne q]
      -- Show `laurentComp φ = (laurentComp σ).comp (laurentComp φ)` on `ratFuncExpandAt y0 q`!
      have hpoly : ∀ p : Polynomial ℚ_[7],
          laurentComp φ hφ0 hφ_ne (ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p)) =
            laurentComp σ hσ0 hσ_ne (laurentComp φ hφ0 hφ_ne (ratFuncExpandAt y0
              (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p))) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 =>
          rw [map_add, map_add, map_add, map_add]
          exact congrArg₂ (· + ·) ih1 ih2
        | monomial k a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          have hC : laurentComp φ hφ0 hφ_ne (ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C a))) =
              laurentComp σ hσ0 hσ_ne (laurentComp φ hφ0 hφ_ne (ratFuncExpandAt y0
                (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C a)))) := by
            rw [ratFuncExpandAt_C, laurentComp_C, laurentComp_C]
          have hX : laurentComp φ hφ0 hφ_ne (ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X)) =
              laurentComp σ hσ0 hσ_ne (laurentComp φ hφ0 hφ_ne (ratFuncExpandAt y0
                (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X))) := by
            rw [ratFuncExpandAt_X, map_add, laurentComp_C, laurentComp_single_one,
              map_add, laurentComp_C, laurentComp_ofPS, hcomp_φ]
          simp only [map_mul, map_pow]
          exact congrArg₂ (· * ·) hC (congrArg (· ^ k) hX)
      rcases IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℚ_[7])) q with ⟨⟨p, s⟩, rfl⟩
      dsimp only
      rw [IsFractionRing.mk'_eq_div (A := Polynomial ℚ_[7]) (K := RatFunc ℚ_[7]) s,
        map_div₀, map_div₀, map_div₀]
      exact congrArg₂ (· / ·) (hpoly p) (hpoly s.1)
    · change QuadAlg.evalAt (ofPSQ xPS2) hrt2 (QuadAlg.map (laurentComp φ hφ0 hφ_ne)
        (ι2 (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])))) =
        laurentComp σ hσ0 hσ_ne (ptLaurentEmb Q m (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])))
      rw [hι2_root]
      have h1 : QuadAlg.evalAt (ofPSQ xPS2) hrt2 (QuadAlg.map (laurentComp φ hφ0 hφ_ne) QuadAlg.root) =
          ofPSQ xPS2 := by simp [QuadAlg.evalAt, QuadAlg.map, QuadAlg.root]
      rw [h1]
      have hr : AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7]) =
          algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]) :=
        (Stage2.affToFuncField_root ℚ_[7]).symm
      rw [hr, haffX, laurentComp_ofPS, hcomp_σ]
  -- Now apply `laurent_res_comp` on `φ` (`e = 2`) and `σ` (`e = 1`) and cancel `2`!
  let G : Stage2.QfFuncField ℚ_[7] := H / Stage2.Q_X_func ℚ_[7]
  have htr_comp : laurentComp φ hφ0 hφ_ne (ι2 G).trace =
      ptLaurentEmb Q m G + laurentComp σ hσ0 hσ_ne (ptLaurentEmb Q m G) := by
    rw [← QuadAlg.map_trace, ← QuadAlg.evalAt_add_evalAt (ofPSQ xPS) (ofPSQ xPS2) hrt1 hrt2 hsum_rt]
    exact congrArg₂ (· + ·) (RingHom.congr_fun hev1_eq G) (RingHom.congr_fun hev2_eq G)
  have hres_φ := laurent_res_comp φ hφ0 2 (by omega) uφ huφ0 hφ_eq (ι2 G).trace
  have hdφ_chain : psComp (psDeriv φ) σ * psDeriv σ = psDeriv φ := by
    rw [← psDeriv_psComp hσ0, hcomp_φ]
  have hres_σ : (laurentComp σ hσ0 hσ_ne (ptLaurentEmb Q m G) * ofPSQ (psDeriv φ)).coeff (-1) =
      (ptLaurentEmb Q m G * ofPSQ (psDeriv φ)).coeff (-1) := by
    have hmul : laurentComp σ hσ0 hσ_ne (ptLaurentEmb Q m G) * ofPSQ (psDeriv φ) =
        laurentComp σ hσ0 hσ_ne (ptLaurentEmb Q m G * ofPSQ (psDeriv φ)) * ofPSQ (psDeriv σ) := by
      rw [map_mul, laurentComp_ofPS, mul_assoc, ← map_mul, hdφ_chain]
    rw [hmul]
    have h := laurent_res_comp σ hσ0 1 le_rfl uσ huσ0 (by simpa using hσ_eq)
      (ptLaurentEmb Q m G * ofPSQ (psDeriv φ))
    rw [Nat.cast_one, one_mul] at h; exact h
  have h2eq : (2 : ℚ_[7]) * ((ι2 G).trace).coeff (-1) =
      (2 : ℚ_[7]) * (ptLaurentEmb Q m G * ofPSQ (psDeriv φ)).coeff (-1) := by
    rw [show (2 : ℚ_[7]) = ((2 : ℕ) : ℚ_[7]) from by norm_num, ← hres_φ, htr_comp, add_mul,
      HahnSeries.coeff_add, hres_σ]
    ring
  have hres_eq : ((ι2 G).trace).coeff (-1) = (ptLaurentEmb Q m G * ofPSQ (psDeriv φ)).coeff (-1) :=
    mul_left_cancel₀ (by norm_num : (2 : ℚ_[7]) ≠ 0) h2eq
  have hdφ : ofPSQ (psDeriv φ) = -ofPSQ ω2 * ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) := by
    have h1 := ptLaurentEmb_omegaPull2_mul_Q_X Q m
    rw [haffY, laurentDeriv_ofPS] at h1
    have h2 : psDeriv φ = psDeriv yPS := by simp [φ, psDeriv_sub, psDeriv_C]
    rw [h2]
    change ofPSQ ω2 * ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) = -ofPSQ (psDeriv yPS) at h1
    linear_combination h1
  have hmul : ptLaurentEmb Q m G * ofPSQ (psDeriv φ) = -(ptLaurentEmb Q m H * ofPSQ ω2) := by
    dsimp only [G]; rw [hdφ, map_div₀]
    have hqx_ne : ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) ≠ 0 := fun h0 =>
      Stage2.Q_X_func_ne_zero ℚ_[7] ((ptLaurentEmb Q m).injective (h0.trans (map_zero _).symm))
    field_simp [hqx_ne]
  rw [hres_eq, hmul, HahnSeries.coeff_neg]

private lemma disk_xPt_inj_on_fiber {y0 : ℚ_[7]} {p1 p2 : Disk11 × ℤ_[7]}
    (hz1 : evalPS (7 * p1.2) (dvd_mul_right 7 p1.2) (diskSpec p1.1).zPS ≠ 0)
    (hz2 : evalPS (7 * p2.2) (dvd_mul_right 7 p2.2) (diskSpec p2.1).zPS ≠ 0)
    (hy1 : (evalPS (7 * p1.2) (dvd_mul_right 7 p1.2) (diskSpec p1.1).yPS : ℚ_[7]) /
      (evalPS (7 * p1.2) (dvd_mul_right 7 p1.2) (diskSpec p1.1).zPS : ℚ_[7]) = y0)
    (hy2 : (evalPS (7 * p2.2) (dvd_mul_right 7 p2.2) (diskSpec p2.1).yPS : ℚ_[7]) /
      (evalPS (7 * p2.2) (dvd_mul_right 7 p2.2) (diskSpec p2.1).zPS : ℚ_[7]) = y0)
    (hx : (evalPS (7 * p1.2) (dvd_mul_right 7 p1.2) (diskSpec p1.1).xPS : ℚ_[7]) /
      (evalPS (7 * p1.2) (dvd_mul_right 7 p1.2) (diskSpec p1.1).zPS : ℚ_[7]) =
      (evalPS (7 * p2.2) (dvd_mul_right 7 p2.2) (diskSpec p2.1).xPS : ℚ_[7]) /
      (evalPS (7 * p2.2) (dvd_mul_right 7 p2.2) (diskSpec p2.1).zPS : ℚ_[7])) :
    p1 = p2 := by
  obtain ⟨_, _, hQ1, _, _, _, _, _, _, _, _, hpt1, _⟩ := disk_aff_ps_spec p1.1 p1.2 hz1
  obtain ⟨_, _, hQ2, _, _, _, _, _, _, _, _, hpt2, _⟩ := disk_aff_ps_spec p2.1 p2.2 hz2
  have hpt : diskParamPt p1.1 p1.2 = diskParamPt p2.1 p2.2 := by
    rw [hpt1, hpt2]; simp only [hx, hy1, hy2]
  have ⟨hq, hm⟩ := diskParamPt_inj hpt
  exact Prod.ext hq hm

private lemma linear_branch_contrib (y0 x_s : ℚ_[7])
    (T_y0 : Finset (Disk11 × ℤ_[7]))
    (hT_aff : ∀ p ∈ T_y0, evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS ≠ 0)
    (hT_y0 : ∀ p ∈ T_y0,
      (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).yPS : ℚ_[7]) /
      (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS : ℚ_[7]) = y0)
    (H : Stage2.QfFuncField ℚ_[7])
    (hH_hol : ∀ w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing ℚ_[7]),
      Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 ∈ w.asIdeal →
      (∀ p ∈ T_y0, Stage2.Place.fin w ≠ Stage2.ptPlace (diskParamPt p.1 p.2)) →
      ∀ hH0 : H ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 H hH0))
    (xPS : PowerSeries ℚ_[7]) (hx0 : PowerSeries.coeff 0 xPS = x_s)
    (hQ : qfPoly xPS (PowerSeries.C y0 + PowerSeries.X) 1 = 0)
    (hQ0 : qfPoly x_s y0 1 = 0) (hDx0 : qfDx x_s y0 1 ≠ 0) :
    (liftExpandAtLinear y0 xPS hQ (H / Stage2.Q_X_func ℚ_[7])).coeff (-1) =
      -∑ p ∈ T_y0.filter (fun p =>
          (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).xPS : ℚ_[7]) /
          (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS : ℚ_[7]) = x_s),
        (ptLaurentEmb p.1 p.2 H *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).omegaPullPS 2)))).coeff (-1) := by
  let S := T_y0.filter (fun p =>
    (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).xPS : ℚ_[7]) /
    (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS : ℚ_[7]) = x_s)
  change (liftExpandAtLinear y0 xPS hQ (H / Stage2.Q_X_func ℚ_[7])).coeff (-1) = -∑ p ∈ S, _
  by_cases hS : S.Nonempty
  · rcases hS with ⟨p0, hp0⟩
    have hS_eq : S = {p0} := by
      ext p; simp only [Finset.mem_singleton]
      constructor
      · intro hp
        have hpT := (Finset.mem_filter.mp hp).1
        have hp0T := (Finset.mem_filter.mp hp0).1
        exact disk_xPt_inj_on_fiber (hT_aff p hpT) (hT_aff p0 hp0T) (hT_y0 p hpT) (hT_y0 p0 hp0T)
          ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp0).2.symm)
      · rintro rfl; exact hp0
    rw [hS_eq, Finset.sum_singleton]
    have hp0T := (Finset.mem_filter.mp hp0).1
    exact pole_linear_res_match p0.1 p0.2 (hT_aff p0 hp0T) x_s y0
      (Finset.mem_filter.mp hp0).2.symm (hT_y0 p0 hp0T).symm xPS hx0 hQ hDx0 H
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty, neg_zero]
    refine nonpole_linear_res_zero y0 x_s xPS hx0 hQ hQ0 hDx0 H (hH_hol _ ?_ ?_)
    · change Stage2.evAffPt x_s y0 hQ0 (Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0) = 0
      rw [map_sub, Stage2.evAffPt_affY, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    · intro p hp heq
      obtain ⟨_, _, hQp, _, _, _, _, _, _, _, _, hptp, hplp⟩ := disk_aff_ps_spec p.1 p.2 (hT_aff p hp)
      rw [hplp] at heq
      have hpt_eq : Stage2.mkAffPt x_s y0 hQ0 = diskParamPt p.1 p.2 :=
        Stage2.ptPlace_injective ℚ_[7] (by rw [Stage2.ptPlace_mkAffPt, heq, hplp])
      rw [hptp] at hpt_eq
      have hx_eq : (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).xPS : ℚ_[7]) /
          (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS : ℚ_[7]) = x_s := by
        unfold Stage2.mkAffPt at hpt_eq
        rw [Stage2.mkPt_eq_iff] at hpt_eq
        rcases hpt_eq with ⟨u, hu, hx, _, hz⟩
        have hu1 : u = 1 := by linear_combination -hz
        subst hu1; linear_combination -hx
      exact hS ⟨p, Finset.mem_filter.mpr ⟨hp, hx_eq⟩⟩

private lemma double_root_quad_contrib (y0 x_d : ℚ_[7])
    (T_y0 : Finset (Disk11 × ℤ_[7]))
    (hT_aff : ∀ p ∈ T_y0, evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS ≠ 0)
    (hT_y0 : ∀ p ∈ T_y0,
      (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).yPS : ℚ_[7]) /
      (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS : ℚ_[7]) = y0)
    (H : Stage2.QfFuncField ℚ_[7])
    (hH_hol : ∀ w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing ℚ_[7]),
      Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 ∈ w.asIdeal →
      (∀ p ∈ T_y0, Stage2.Place.fin w ≠ Stage2.ptPlace (diskParamPt p.1 p.2)) →
      ∀ hH0 : H ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 H hH0))
    (hQd : qfPoly x_d y0 1 = 0) (hDx_d : qfDx x_d y0 1 = 0)
    (aPS bPS cPS : PowerSeries ℚ_[7])
    (hfac : ∀ t : PowerSeries ℚ_[7],
      qfPoly t (PowerSeries.C y0 + PowerSeries.X) 1 = (t - aPS) * (t ^ 2 + bPS * t + cPS))
    (hb0 : PowerSeries.constantCoeff bPS = -2 * x_d)
    (hc0 : PowerSeries.constantCoeff cPS = x_d ^ 2)
    (ha0_ne : PowerSeries.constantCoeff aPS ≠ x_d)
    (ι2 : Stage2.QfFuncField ℚ_[7] →+*
      QuadAlg (LaurentSeries ℚ_[7])
        (HahnSeries.ofPowerSeries ℤ ℚ_[7] bPS) (HahnSeries.ofPowerSeries ℤ ℚ_[7] cPS))
    (hι2_of : ∀ q : RatFunc ℚ_[7],
      ι2 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) q) = QuadAlg.ofScalar (ratFuncExpandAt y0 q))
    (hι2_root : ι2 (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) = QuadAlg.root) :
    ((ι2 (H / Stage2.Q_X_func ℚ_[7])).trace).coeff (-1) =
      -∑ p ∈ T_y0.filter (fun p =>
          (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).xPS : ℚ_[7]) /
          (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS : ℚ_[7]) = x_d),
        (ptLaurentEmb p.1 p.2 H *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).omegaPullPS 2)))).coeff (-1) := by
  let S := T_y0.filter (fun p =>
    (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).xPS : ℚ_[7]) /
    (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS : ℚ_[7]) = x_d)
  change ((ι2 (H / Stage2.Q_X_func ℚ_[7])).trace).coeff (-1) = -∑ p ∈ S, _
  by_cases hS : S.Nonempty
  · rcases hS with ⟨p0, hp0⟩
    have hS_eq : S = {p0} := by
      ext p; simp only [Finset.mem_singleton]
      constructor
      · intro hp
        have hpT := (Finset.mem_filter.mp hp).1
        have hp0T := (Finset.mem_filter.mp hp0).1
        exact disk_xPt_inj_on_fiber (hT_aff p hpT) (hT_aff p0 hp0T) (hT_y0 p hpT) (hT_y0 p0 hp0T)
          ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp0).2.symm)
      · rintro rfl; exact hp0
    rw [hS_eq, Finset.sum_singleton]
    have hp0T := (Finset.mem_filter.mp hp0).1
    exact pole_ramified_quad_res_match p0.1 p0.2 (hT_aff p0 hp0T) x_d y0
      (Finset.mem_filter.mp hp0).2.symm (hT_y0 p0 hp0T).symm hDx_d aPS bPS cPS hfac hb0 ha0_ne
      ι2 hι2_of hι2_root H
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty, neg_zero]
    have hcop0 : PowerSeries.constantCoeff (aPS ^ 2 + bPS * aPS + cPS) ≠ 0 := by
      simp only [map_add, map_mul, map_pow, hb0, hc0]
      have hsq : PowerSeries.constantCoeff aPS ^ 2 + (-2 * x_d) * PowerSeries.constantCoeff aPS + x_d ^ 2 =
          (PowerSeries.constantCoeff aPS - x_d) ^ 2 := by ring
      rw [hsq]; exact pow_ne_zero 2 (sub_ne_zero.mpr ha0_ne)
    refine nonpole_quad_res_zero y0 aPS bPS cPS hfac hcop0 ι2 hι2_of hι2_root H
      (Or.inr ⟨x_d, hQd, hb0, hc0, hH_hol _ ?_ ?_⟩)
    · change Stage2.evAffPt x_d y0 hQd (Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0) = 0
      rw [map_sub, Stage2.evAffPt_affY, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    · intro p hp heq
      obtain ⟨_, _, hQp, _, _, _, _, _, _, _, _, hptp, hplp⟩ := disk_aff_ps_spec p.1 p.2 (hT_aff p hp)
      rw [hplp] at heq
      have hpt_eq : Stage2.mkAffPt x_d y0 hQd = diskParamPt p.1 p.2 :=
        Stage2.ptPlace_injective ℚ_[7] (by rw [Stage2.ptPlace_mkAffPt, heq, hplp])
      rw [hptp] at hpt_eq
      have hx_eq : (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).xPS : ℚ_[7]) /
          (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS : ℚ_[7]) = x_d := by
        unfold Stage2.mkAffPt at hpt_eq
        rw [Stage2.mkPt_eq_iff] at hpt_eq
        rcases hpt_eq with ⟨u, hu, hx, _, hz⟩
        have hu1 : u = 1 := by linear_combination -hz
        subst hu1; linear_combination -hx
      exact hS ⟨p, Finset.mem_filter.mpr ⟨hp, hx_eq⟩⟩

/-- **Unified Finite-`y0` Fiber Trace Matching**:
For any `y0 : ℚ_[7]`, nonempty `T_y0` of affine disk points over `y0`, and `H ∈ QfFuncField ℚ_[7]`
regular at every finite place over `y0` outside `T_y0`:
`(ratFuncExpandAt y0 (Tr (H / Q_X))).coeff (-1) = -∑ p ∈ T_y0, (ptLaurentEmb p.1 p.2 H * ω2).coeff (-1)`. -/
theorem finite_fiber_res_match (y0 : ℚ_[7])
    (T_y0 : Finset (Disk11 × ℤ_[7]))
    (hT_ne : T_y0.Nonempty)
    (hT_aff : ∀ p ∈ T_y0, evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS ≠ 0)
    (hT_y0 : ∀ p ∈ T_y0,
      (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).yPS : ℚ_[7]) /
      (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS : ℚ_[7]) = y0)
    (H : Stage2.QfFuncField ℚ_[7])
    (hH_hol : ∀ w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing ℚ_[7]),
      Stage2.affY ℚ_[7] - algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) y0 ∈ w.asIdeal →
      (∀ p ∈ T_y0, Stage2.Place.fin w ≠ Stage2.ptPlace (diskParamPt p.1 p.2)) →
      ∀ hH0 : H ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 H hH0)) :
    (ratFuncExpandAt y0 (Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
      (H / Stage2.Q_X_func ℚ_[7]))).coeff (-1) =
    -∑ p ∈ T_y0,
      (ptLaurentEmb p.1 p.2 H *
        HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS p.2 ((diskSpec p.1).omegaPullPS 2)))).coeff (-1) := by
  let xPt : Disk11 × ℤ_[7] → ℚ_[7] := fun p =>
    (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).xPS : ℚ_[7]) /
    (evalPS (7 * p.2) (dvd_mul_right 7 p.2) (diskSpec p.1).zPS : ℚ_[7])
  have hQ_p : ∀ p ∈ T_y0, qfPoly (xPt p) y0 1 = 0 := fun p hp => by
    obtain ⟨_, _, hQp, _, _, _, _, _, _, _, _, _, _⟩ := disk_aff_ps_spec p.1 p.2 (hT_aff p hp)
    rwa [hT_y0 p hp] at hQp
  -- Step 1: Exhibit at least one SIMPLE root `x_s` of `Q(X, y0, 1) = 0` in `ℚ_[7]`!
  rcases hT_ne with ⟨p0, hp0⟩
  have hex_simple : ∃ x_s : ℚ_[7], qfPoly x_s y0 1 = 0 ∧ qfDx x_s y0 1 ≠ 0 := by
    by_cases hDx : qfDx (xPt p0) y0 1 = 0
    · let x_d := xPt p0
      have hQd : qfPoly x_d y0 1 = 0 := hQ_p p0 hp0
      have hDxx : 6 * x_d - 2 * (y0 ^ 2 + 3) ≠ 0 := qfDxx_ne_zero_of_qfDx_eq_zero hQd hDx
      let x_s : ℚ_[7] := (y0 ^ 2 + 3) - 2 * x_d
      have hne_sd : x_s - x_d ≠ 0 := fun h0 => hDxx (by dsimp only [x_s] at h0; linear_combination -2 * h0)
      have hfac0 : ∀ t : ℚ_[7], qfPoly t y0 1 = (t - x_s) * (t - x_d) ^ 2 := fun t => by
        unfold qfPoly at hQd ⊢; unfold qfDx at hDx; dsimp only [x_s]
        linear_combination (t - x_d) * hDx + hQd
      refine ⟨x_s, by rw [hfac0 x_s, sub_self, zero_mul], ?_⟩
      have hDx_s : qfDx x_s y0 1 = (x_s - x_d) ^ 2 := by
        unfold qfDx at hDx ⊢; dsimp only [x_s]; linear_combination hDx
      rw [hDx_s]; exact pow_ne_zero 2 hne_sd
    · exact ⟨xPt p0, hQ_p p0 hp0, hDx⟩
  rcases hex_simple with ⟨x_s, hQs, hDxs⟩
  -- Step 2: Lift `x_s` by Hensel to `aPS ∈ ℚ_[7][[u]]` and factor `Q(X, y0 + u, 1) = (X - aPS) * (X^2 + bPS * X + cPS)`.
  obtain ⟨aPS, ha0, hQ_a⟩ := ps_hensel_qf_x y0 x_s hQs hDxs
  let Y0 : PowerSeries ℚ_[7] := PowerSeries.C y0 + PowerSeries.X
  let bPS : PowerSeries ℚ_[7] := aPS - (Y0 ^ 2 + 3)
  let cPS : PowerSeries ℚ_[7] := aPS ^ 2 - (Y0 ^ 2 + 3) * aPS + (Y0 ^ 3 + 2 * Y0 + 1)
  have hfac_ps : ∀ t : PowerSeries ℚ_[7], qfPoly t Y0 1 = (t - aPS) * (t ^ 2 + bPS * t + cPS) := fun t => by
    unfold qfPoly at hQ_a ⊢; dsimp only [bPS, cPS]; linear_combination hQ_a
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  have hfac_poly : (Stage2.qfPolyY_ratFunc ℚ_[7]).map (ratFuncExpandAt y0) =
      (Polynomial.X - Polynomial.C (ofPSQ aPS)) *
      (Polynomial.X ^ 2 + Polynomial.C (ofPSQ bPS) * Polynomial.X + Polynomial.C (ofPSQ cPS)) := by
    have h0 := congrArg ofPSQ hQ_a
    rw [Stage2.map_qfPoly, map_one, map_zero] at h0
    have hY0L : ofPSQ Y0 = ratFuncExpandAt y0 (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X) := by
      rw [ratFuncExpandAt_X]; dsimp only [Y0]; rw [map_add, ofPS_C]; congr 1
      ext n; cases n with
      | ofNat m =>
        change (HahnSeries.ofPowerSeries ℤ ℚ_[7] PowerSeries.X).coeff (m : ℤ) =
          (HahnSeries.single (1 : ℤ) (1 : ℚ_[7])).coeff (m : ℤ)
        rw [ofPS_coeff_nat, HahnSeries.coeff_single, PowerSeries.coeff_X]
        by_cases hm : m = 1
        · subst hm; simp
        · have hmz : (m : ℤ) ≠ 1 := by omega
          simp [hm, hmz]
      | negSucc m =>
        rw [ofPS_coeff_neg _ (Int.negSucc_lt_zero m), HahnSeries.coeff_single]
        simp [show (Int.negSucc m ≠ (1 : ℤ)) by omega]
    rw [map_qfPolyY_ratFunc (ratFuncExpandAt y0), ← hY0L]
    have hfac := qfPoly_cubic_factor (ofPSQ aPS) (ofPSQ Y0) h0
    simpa only [bPS, cPS, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using hfac
  have ha0_c : PowerSeries.constantCoeff aPS = x_s :=
    (congrFun PowerSeries.coeff_zero_eq_constantCoeff aPS).symm.trans ha0
  have hY0_c : PowerSeries.constantCoeff Y0 = y0 := by simp [Y0]
  let b0 : ℚ_[7] := PowerSeries.constantCoeff bPS
  let c0 : ℚ_[7] := PowerSeries.constantCoeff cPS
  have hfac0 : ∀ t : ℚ_[7], qfPoly t y0 1 = (t - x_s) * (t ^ 2 + b0 * t + c0) := fun t => by
    have h := congrArg PowerSeries.constantCoeff (hfac_ps (PowerSeries.C t))
    rw [Stage2.map_qfPoly, map_one, PowerSeries.constantCoeff_C, hY0_c] at h
    simpa only [map_add, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_C, ha0_c] using h
  have hcop0 : PowerSeries.constantCoeff (aPS ^ 2 + bPS * aPS + cPS) ≠ 0 := by
    have hval : PowerSeries.constantCoeff (aPS ^ 2 + bPS * aPS + cPS) = qfDx x_s y0 1 := by
      dsimp only [bPS, cPS]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, ha0_c, hY0_c]
      unfold qfDx; ring
    rw [hval]; exact hDxs
  have hcop_L : ofPSQ aPS ^ 2 + ofPSQ bPS * ofPSQ aPS + ofPSQ cPS ≠ 0 := fun h0 =>
    hcop0 (by
      have h1 : aPS ^ 2 + bPS * aPS + cPS = 0 :=
        ofPS_injective (by simpa [map_add, map_mul, map_pow] using h0)
      rw [h1, map_zero])
  let ι1 := liftExpandAtLinear y0 aPS hQ_a
  let ι2 : Stage2.QfFuncField ℚ_[7] →+* QuadAlg (LaurentSeries ℚ_[7]) (ofPSQ bPS) (ofPSQ cPS) :=
    QuadAlg.liftQfFuncField (ratFuncExpandAt y0) (ofPSQ bPS) (ofPSQ cPS) ⟨ofPSQ aPS, hfac_poly⟩
  have htr_split12 : ratFuncExpandAt y0 (Algebra.trace (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
        (H / Stage2.Q_X_func ℚ_[7])) =
      ι1 (H / Stage2.Q_X_func ℚ_[7]) + (ι2 (H / Stage2.Q_X_func ℚ_[7])).trace :=
    trace_cubic_split_linear_quad (ratFuncExpandAt y0) (ofPSQ aPS) (ofPSQ bPS) (ofPSQ cPS) hcop_L
      ι1 (liftExpandAtLinear_of y0 aPS hQ_a) (liftExpandAtLinear_root y0 aPS hQ_a)
      ι2 (QuadAlg.liftQfFuncField_of (ratFuncExpandAt y0) (ofPSQ bPS) (ofPSQ cPS) ⟨ofPSQ aPS, hfac_poly⟩)
      (QuadAlg.liftQfFuncField_root (ratFuncExpandAt y0) (ofPSQ bPS) (ofPSQ cPS) ⟨ofPSQ aPS, hfac_poly⟩)
      (H / Stage2.Q_X_func ℚ_[7])
  have h1_contrib := linear_branch_contrib y0 x_s T_y0 hT_aff hT_y0 H hH_hol aPS ha0 hQ_a hQs hDxs
  -- Step 3: Split into the 3 exhaustive cases for `X^2 + b0 * X + c0`!
  by_cases hroot : ∃ r : ℚ_[7], r ^ 2 + b0 * r + c0 = 0
  · rcases hroot with ⟨r1, hr1⟩
    let r2 : ℚ_[7] := -b0 - r1
    have hr1_add_r2 : r1 + r2 = -b0 := by dsimp only [r2]; ring
    have hr1_mul_r2 : r1 * r2 = c0 := by dsimp only [r2]; linear_combination -hr1
    have hfac_3 : ∀ t : ℚ_[7], qfPoly t y0 1 = (t - x_s) * ((t - r1) * (t - r2)) := fun t => by
      rw [hfac0 t]; congr 1; linear_combination -t * hr1_add_r2 - hr1_mul_r2
    have hDx_of_fac : ∀ t : ℚ_[7], qfDx t y0 1 = (t - r1) * (t - r2) + (t - x_s) * ((t - r1) + (t - r2)) := by
      have h0 := hfac_3 0; have h1 := hfac_3 1; have hm1 := hfac_3 (-1)
      unfold qfPoly at h0 h1 hm1
      have hsum : x_s + r1 + r2 = y0 ^ 2 + 3 := by linear_combination (1 / 2 : ℚ_[7]) * (h1 + hm1 - 2 * h0)
      have hsym2 : x_s * r1 + x_s * r2 + r1 * r2 = y0 ^ 3 + 2 * y0 + 1 := by
        linear_combination -(1 / 2 : ℚ_[7]) * (h1 - hm1)
      intro t; unfold qfDx
      linear_combination 2 * t * hsum - hsym2
    have hT_roots : ∀ p ∈ T_y0, xPt p = x_s ∨ xPt p = r1 ∨ xPt p = r2 := fun p hp => by
      have h := hQ_p p hp; rw [hfac_3] at h
      rcases mul_eq_zero.mp h with hs | hq
      · exact Or.inl (sub_eq_zero.mp hs)
      · rcases mul_eq_zero.mp hq with h1 | h2
        · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h2))
    by_cases heq_r : r1 = r2
    · -- Case B: Simple root `x_s` + double root `r1 = r2 ≠ x_s`!
      have hb0_eq : b0 = -2 * r1 := by linear_combination hr1_add_r2 + heq_r
      have hc0_eq : c0 = r1 ^ 2 := by linear_combination -hr1_mul_r2 - r1 * heq_r
      have hne_sr : x_s ≠ r1 := fun h => by
        apply hcop0
        simp only [map_add, map_mul, map_pow, ha0_c, h]
        change r1 ^ 2 + b0 * r1 + c0 = 0; exact hr1
      have hQr1 : qfPoly r1 y0 1 = 0 := by rw [hfac_3]; simp
      have hDx_r1 : qfDx r1 y0 1 = 0 := by rw [hDx_of_fac r1, ← heq_r]; simp
      have h2_contrib := double_root_quad_contrib y0 r1 T_y0 hT_aff hT_y0 H hH_hol hQr1 hDx_r1
        aPS bPS cPS hfac_ps hb0_eq hc0_eq (by rw [ha0_c]; exact hne_sr)
        ι2 (QuadAlg.liftQfFuncField_of (ratFuncExpandAt y0) (ofPSQ bPS) (ofPSQ cPS) ⟨ofPSQ aPS, hfac_poly⟩)
        (QuadAlg.liftQfFuncField_root (ratFuncExpandAt y0) (ofPSQ bPS) (ofPSQ cPS) ⟨ofPSQ aPS, hfac_poly⟩)
      rw [htr_split12, HahnSeries.coeff_add, h1_contrib, h2_contrib, ← neg_add]
      congr 1
      have hpart : T_y0 = T_y0.filter (fun p => xPt p = x_s) ∪ T_y0.filter (fun p => xPt p = r1) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          rcases hT_roots p hp with hs | hr | hr
          · exact Or.inl ⟨hp, hs⟩
          · exact Or.inr ⟨hp, hr⟩
          · exact Or.inr ⟨hp, hr.trans heq_r.symm⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hdisj : Disjoint (T_y0.filter (fun p => xPt p = x_s)) (T_y0.filter (fun p => xPt p = r1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact hne_sr ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.sum_union hdisj, ← hpart]
    · -- Case A: 3 distinct simple roots `x_s, r1, r2`!
      have hne_sr1 : x_s ≠ r1 := fun h => by
        apply hcop0
        simp only [map_add, map_mul, map_pow, ha0_c, h]
        change r1 ^ 2 + b0 * r1 + c0 = 0; exact hr1
      have hne_sr2 : x_s ≠ r2 := fun h => by
        apply hcop0
        simp only [map_add, map_mul, map_pow, ha0_c, h]
        change r2 ^ 2 + b0 * r2 + c0 = 0
        linear_combination -r2 * hr1_add_r2 - hr1_mul_r2
      have hQr1 : qfPoly r1 y0 1 = 0 := by rw [hfac_3]; simp
      have hQr2 : qfPoly r2 y0 1 = 0 := by rw [hfac_3]; simp
      have hDx_r1 : qfDx r1 y0 1 ≠ 0 := by
        rw [hDx_of_fac r1]; simp only [sub_self, zero_mul, zero_add]
        exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne_sr1)) (sub_ne_zero.mpr heq_r)
      have hDx_r2 : qfDx r2 y0 1 ≠ 0 := by
        rw [hDx_of_fac r2]; simp only [sub_self, mul_zero, zero_add, add_zero]
        exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne_sr2)) (sub_ne_zero.mpr (Ne.symm heq_r))
      obtain ⟨r1PS, hr1_0, hQ_r1⟩ := ps_hensel_qf_x y0 r1 hQr1 hDx_r1
      obtain ⟨r2PS, hr2_0, hQ_r2⟩ := ps_hensel_qf_x y0 r2 hQr2 hDx_r2
      have hne_ps : ∀ u v : PowerSeries ℚ_[7], PowerSeries.coeff 0 u ≠ PowerSeries.coeff 0 v →
          ofPSQ u ≠ ofPSQ v := fun u v hne heq => hne (by rw [ofPS_injective heq])
      have h01 : ofPSQ aPS ≠ ofPSQ r1PS := hne_ps aPS r1PS (by rw [ha0, hr1_0]; exact hne_sr1)
      have h02 : ofPSQ aPS ≠ ofPSQ r2PS := hne_ps aPS r2PS (by rw [ha0, hr2_0]; exact hne_sr2)
      have h12 : ofPSQ r1PS ≠ ofPSQ r2PS := hne_ps r1PS r2PS (by rw [hr1_0, hr2_0]; exact heq_r)
      let ιr1 := liftExpandAtLinear y0 r1PS hQ_r1
      let ιr2 := liftExpandAtLinear y0 r2PS hQ_r2
      have htr_3 := trace_cubic_split_three_linear (ratFuncExpandAt y0)
        ![ofPSQ aPS, ofPSQ r1PS, ofPSQ r2PS] h01 h02 h12
        ![ι1, ιr1, ιr2]
        (fun i r => by fin_cases i <;> simp [ι1, ιr1, ιr2, liftExpandAtLinear_of])
        (fun i => by fin_cases i <;> simp [ι1, ιr1, ιr2, liftExpandAtLinear_root, ofPSQ])
        (H / Stage2.Q_X_func ℚ_[7])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at htr_3
      have hr1_contrib := linear_branch_contrib y0 r1 T_y0 hT_aff hT_y0 H hH_hol r1PS hr1_0 hQ_r1 hQr1 hDx_r1
      have hr2_contrib := linear_branch_contrib y0 r2 T_y0 hT_aff hT_y0 H hH_hol r2PS hr2_0 hQ_r2 hQr2 hDx_r2
      rw [htr_3, HahnSeries.coeff_add, HahnSeries.coeff_add, h1_contrib, hr1_contrib, hr2_contrib]
      have hneg3 : ∀ u v w : ℚ_[7], -u + -v + -w = -(u + v + w) := fun _ _ _ => by ring
      rw [hneg3]; congr 1
      let S0 := T_y0.filter (fun p => xPt p = x_s)
      let S1 := T_y0.filter (fun p => xPt p = r1)
      let S2 := T_y0.filter (fun p => xPt p = r2)
      have hd01 : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact hne_sr1 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hd01_2 : Disjoint (S0 ∪ S1) S2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rw [Finset.mem_union] at h1
        rcases h1 with h0 | h1'
        · exact hne_sr2 ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h2).2)
        · exact heq_r ((Finset.mem_filter.mp h1').2.symm.trans (Finset.mem_filter.mp h2).2)
      have hpart : T_y0 = (S0 ∪ S1) ∪ S2 := by
        ext p; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          rcases hT_roots p hp with hs | h1 | h2
          · exact Or.inl (Or.inl ⟨hp, hs⟩)
          · exact Or.inl (Or.inr ⟨hp, h1⟩)
          · exact Or.inr ⟨hp, h2⟩
        · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      rw [← Finset.sum_union hd01, ← Finset.sum_union hd01_2, ← hpart]
  · -- Case C: Simple root `x_s` + root-free quadratic `X^2 + b0*X + c0`!
    push Not at hroot
    have h2_zero : ((ι2 (H / Stage2.Q_X_func ℚ_[7])).trace).coeff (-1) = 0 := by
      refine nonpole_quad_res_zero y0 aPS bPS cPS hfac_ps hcop0 ι2
        (QuadAlg.liftQfFuncField_of (ratFuncExpandAt y0) (ofPSQ bPS) (ofPSQ cPS) ⟨ofPSQ aPS, hfac_poly⟩)
        (QuadAlg.liftQfFuncField_root (ratFuncExpandAt y0) (ofPSQ bPS) (ofPSQ cPS) ⟨ofPSQ aPS, hfac_poly⟩)
        H (Or.inl ⟨hroot, ?_⟩)
      intro w hw_Y hw_notpt
      refine hH_hol w hw_Y (fun p hp heq => ?_)
      obtain ⟨_, _, hQp, _, _, _, _, _, _, _, _, hptp, hplp⟩ := disk_aff_ps_spec p.1 p.2 (hT_aff p hp)
      rw [hplp] at heq
      cases heq
      exact hw_notpt (xPt p) (hQ_p p hp) (by
        have hy := hT_y0 p hp; congr 1)
    rw [htr_split12, HahnSeries.coeff_add, h1_contrib, h2_zero, add_zero]
    congr 1
    have hfilt : T_y0.filter (fun p => xPt p = x_s) = T_y0 := by
      rw [Finset.filter_eq_self]; intro p hp
      have h := hQ_p p hp; rw [hfac0] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (hroot (xPt p)))
    rw [hfilt]

end BdmtvSplitCartan13.Stage4

end MergedPart1

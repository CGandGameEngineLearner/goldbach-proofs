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

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height GRT Differentials & Infinity Series

Universal Euler differential identity on all 11 disks, infinity matching at `P0, P1, P2`,
`Field AInfQ7`, full infinity power series `uInfPS`, and `infL1Emb`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical

/-! ## Section 3: Universal Euler Differential Identity on All 11 Disks -/

private lemma psDeriv_ofNat {K : Type*} [CommRing K] (n : ℕ) [n.AtLeastTwo] :
    psDeriv (OfNat.ofNat n : PowerSeries K) = 0 := by
  have h : (OfNat.ofNat n : PowerSeries K) = PowerSeries.C (OfNat.ofNat n : K) := by
    change (n : PowerSeries K) = PowerSeries.C (n : K); exact (map_natCast PowerSeries.C n).symm
  rw [h]; exact psDeriv_C _

/-- Chain rule for `qfPoly` on `PowerSeries K`. -/
theorem psDeriv_qfPoly {K : Type*} [CommRing K] (x y z : PowerSeries K) :
    psDeriv (qfPoly x y z) =
      qfDx x y z * psDeriv x + qfDy x y z * psDeriv y + qfDz x y z * psDeriv z := by
  unfold qfPoly qfDx qfDy qfDz
  have h2 : psDeriv (2 : PowerSeries K) = 0 := psDeriv_ofNat 2
  have h3 : psDeriv (3 : PowerSeries K) = 0 := psDeriv_ofNat 3
  simp only [psDeriv_add, psDeriv_sub, psDeriv_mul, psDeriv_pow, h2, h3, Nat.cast_ofNat, map_ofNat]
  ring

/-- **Universal Euler Differential Identity** on every `DiskSpec`:
`C S.sign * qfDx x y z = -(derivPS y * z - y * derivPS z) * dQImpPS x y z`. -/
theorem diskSpec_euler_diff (S : DiskSpec) :
    PowerSeries.C S.sign * qfDx S.xPS S.yPS S.zPS =
      -(derivPS S.yPS * S.zPS - S.yPS * derivPS S.zPS) * S.dQImpPS S.xPS S.yPS S.zPS := by
  have heul := euler_qfPoly S.xPS S.yPS S.zPS
  rw [S.qfPoly_PS, mul_zero] at heul
  have hd := congrArg psDeriv S.qfPoly_PS
  rw [psDeriv_qfPoly, psDeriv_zero, psDeriv_eq_derivPS, psDeriv_eq_derivPS, psDeriv_eq_derivPS] at hd
  cases hc : S.chart
  · -- `chartXParamY`: `xPS = 1, yPS = y0 + X, zPS = w, sign = 1, dQImpPS = qfDz`
    have hx : S.xPS = 1 := by simp [DiskSpec.xPS, DiskSpec.coordsFromW, hc]
    have hy : S.yPS = PowerSeries.C S.y0 + PowerSeries.X := by simp [DiskSpec.yPS, DiskSpec.coordsFromW, hc]
    have hdx : derivPS S.xPS = 0 := by rw [hx, ← psDeriv_eq_derivPS, psDeriv_one]
    have hdy : derivPS S.yPS = 1 := by rw [hy, ← psDeriv_eq_derivPS, psDeriv_add, psDeriv_C, psDeriv_X, zero_add]
    have hsg : S.sign = 1 := by simp [DiskSpec.sign, hc]
    have hdq : S.dQImpPS S.xPS S.yPS S.zPS = qfDz S.xPS S.yPS S.zPS := by simp [DiskSpec.dQImpPS, hc]
    rw [hsg, map_one, one_mul, hdq, hdy, one_mul, hx]
    rw [hx, one_mul] at heul
    rw [hdx, mul_zero, zero_add, hdy, mul_one, hx] at hd
    linear_combination heul - S.yPS * hd
  · -- `chartXParamZ`: `xPS = 1, yPS = w, zPS = z0 + X, sign = -1, dQImpPS = qfDy`
    have hx : S.xPS = 1 := by simp [DiskSpec.xPS, DiskSpec.coordsFromW, hc]
    have hz : S.zPS = PowerSeries.C S.z0 + PowerSeries.X := by simp [DiskSpec.zPS, DiskSpec.coordsFromW, hc]
    have hdx : derivPS S.xPS = 0 := by rw [hx, ← psDeriv_eq_derivPS, psDeriv_one]
    have hdz : derivPS S.zPS = 1 := by rw [hz, ← psDeriv_eq_derivPS, psDeriv_add, psDeriv_C, psDeriv_X, zero_add]
    have hsg : S.sign = -1 := by simp [DiskSpec.sign, hc]
    have hdq : S.dQImpPS S.xPS S.yPS S.zPS = qfDy S.xPS S.yPS S.zPS := by simp [DiskSpec.dQImpPS, hc]
    rw [hsg, map_neg, map_one, neg_one_mul, hdq, hdz, mul_one, hx]
    rw [hx, one_mul] at heul
    rw [hdx, mul_zero, zero_add, hdz, mul_one, hx] at hd
    linear_combination -heul + S.zPS * hd
  · -- `chartYParamZ`: `xPS = w, yPS = 1, zPS = z0 + X, sign = 1, dQImpPS = qfDx`
    have hy : S.yPS = 1 := by simp [DiskSpec.yPS, DiskSpec.coordsFromW, hc]
    have hz : S.zPS = PowerSeries.C S.z0 + PowerSeries.X := by simp [DiskSpec.zPS, DiskSpec.coordsFromW, hc]
    have hdy : derivPS S.yPS = 0 := by rw [hy, ← psDeriv_eq_derivPS, psDeriv_one]
    have hdz : derivPS S.zPS = 1 := by rw [hz, ← psDeriv_eq_derivPS, psDeriv_add, psDeriv_C, psDeriv_X, zero_add]
    have hsg : S.sign = 1 := by simp [DiskSpec.sign, hc]
    have hdq : S.dQImpPS S.xPS S.yPS S.zPS = qfDx S.xPS S.yPS S.zPS := by simp [DiskSpec.dQImpPS, hc]
    rw [hsg, map_one, one_mul, hdq, hdy, hdz, hy]; ring

theorem disk_zPS_shift_Q7_ne_zero (Q : Disk11) (m : ℤ_[7]) :
    HahnSeries.ofPowerSeries ℤ ℚ_[7]
      (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS)) ≠ 0 := by
  intro h0
  have h1 : PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS) = 0 :=
    ofPS_injective (h0.trans (map_zero _).symm)
  have h2 : shiftPS m (diskSpec Q).zPS = 0 := by
    apply PowerSeries.ext; intro k
    have hk := congrArg (PowerSeries.coeff k) h1
    rw [PowerSeries.coeff_map, map_zero] at hk
    exact PadicInt.coe_inj.mp hk
  have h3 := congrArg (PowerSeries.map PadicInt.toZMod) (congrArg (shiftPS (-m)) h2)
  rw [shiftPS_neg_cancel, map_zero, map_zero] at h3
  exact disk_yz_not_proportional_mod7 Q 0 1 (Or.inr one_ne_zero) (by simp [h3])

/-- Coordinate projections of `ptLaurentEmb Q m` on `affX`, `affY`, and `Q_X_func`. -/
theorem ptLaurentEmb_affX (Q : Disk11) (m : ℤ_[7]) :
    ptLaurentEmb Q m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7])) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).xPS)) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS)) := by
  change ptLaurentEmb Q m (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.root (Stage2.qfPolyY ℚ_[7]))) = _
  rw [Stage2.affToFuncField_root]
  unfold ptLaurentEmb; dsimp only; exact AdjoinRoot.lift_root _

theorem ptLaurentEmb_affY (Q : Disk11) (m : ℤ_[7]) :
    ptLaurentEmb Q m (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).yPS)) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS)) := by
  change ptLaurentEmb Q m (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) Polynomial.X)) = _
  rw [Stage2.affToFuncField_of]
  unfold ptLaurentEmb; dsimp only
  rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_X _ _

theorem ptLaurentEmb_Q_X (Q : Disk11) (m : ℤ_[7]) :
    ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
        (shiftPS m (qfDx (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS))) /
      (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS))) ^ 3 := by
  set ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  set xL := ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).xPS))
  set yL := ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).yPS))
  set zL := ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS))
  have hz_ne : zL ≠ 0 := disk_zPS_shift_Q7_ne_zero Q m
  have hqx_def : Stage2.Q_X_func ℚ_[7] =
      qfDx (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]))
           (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) 1 := by
    unfold Stage2.Q_X_func Stage2.Q_X_aff qfDx
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  rw [hqx_def, Stage2.map_qfDx, map_one, ptLaurentEmb_affX, ptLaurentEmb_affY]
  have hmap : ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
      (shiftPS m (qfDx (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS))) = qfDx xL yL zL := by
    rw [Stage2.map_qfDx, Stage2.map_qfDx, Stage2.map_qfDx]
  rw [hmap]
  change qfDx (xL / zL) (yL / zL) 1 = qfDx xL yL zL / zL ^ 3
  unfold qfDx; field_simp [hz_ne]

/-- **Core Differential Matching Formula**: on EVERY disk `Q` and EVERY `m : ℤ_[7]`,
`ofPS (shiftPS m (omegaPullPS Q 2)) * ptLaurentEmb Q m Q_X_func = -laurentDeriv (ptLaurentEmb Q m affY)`! -/
theorem ptLaurentEmb_omegaPull2_mul_Q_X (Q : Disk11) (m : ℤ_[7]) :
    HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS 2))) *
      ptLaurentEmb Q m (Stage2.Q_X_func ℚ_[7]) =
      -laurentDeriv (ptLaurentEmb Q m
        (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]))) := by
  let S := diskSpec Q
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  let φ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
    ofPSQ.comp ((PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])).comp (shiftPS m))
  have hz_ne : φ S.zPS ≠ 0 := disk_zPS_shift_Q7_ne_zero Q m
  have hinv_dq : φ S.invDQPS * φ (S.dQImpPS S.xPS S.yPS S.zPS) = 1 := by
    rw [← map_mul, S.invDQPS_mul, map_one]
  have hdq_ne : φ (S.dQImpPS S.xPS S.yPS S.zPS) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hinv_dq; exact zero_ne_one hinv_dq
  have heul := congrArg φ (diskSpec_euler_diff S)
  simp only [map_mul, map_neg, map_sub] at heul
  have hder : ∀ f : PowerSeries ℤ_[7], φ (derivPS f) = laurentDeriv (φ f) := fun f => by
    change ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (derivPS f))) =
      laurentDeriv (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m f)))
    rw [laurentDeriv_ofPS, ← derivPS_shiftPS, ← psDeriv_eq_derivPS, psDeriv_map]
  rw [hder S.yPS, hder S.zPS] at heul
  rw [ptLaurentEmb_Q_X, ptLaurentEmb_affY]
  change φ (PowerSeries.C S.sign * S.zPS * S.invDQPS) * (φ (qfDx S.xPS S.yPS S.zPS) / (φ S.zPS) ^ 3) =
    -laurentDeriv (φ S.yPS / φ S.zPS)
  rw [laurentDeriv_div _ hz_ne]
  rw [map_mul, map_mul]
  have h1 : φ (PowerSeries.C S.sign) * φ S.zPS * φ S.invDQPS * (φ (qfDx S.xPS S.yPS S.zPS) / (φ S.zPS) ^ 3) =
      (φ (PowerSeries.C S.sign) * φ (qfDx S.xPS S.yPS S.zPS)) * φ S.invDQPS / (φ S.zPS) ^ 2 := by
    field_simp [hz_ne]
  rw [h1, heul]
  have h2 : -(laurentDeriv (φ S.yPS) * φ S.zPS - φ S.yPS * laurentDeriv (φ S.zPS)) *
      φ (S.dQImpPS S.xPS S.yPS S.zPS) * φ S.invDQPS =
      -(laurentDeriv (φ S.yPS) * φ S.zPS - φ S.yPS * laurentDeriv (φ S.zPS)) := by
    rw [mul_assoc, mul_comm (φ (S.dQImpPS S.xPS S.yPS S.zPS)), hinv_dq, mul_one]
  rw [h2]; ring

/-- Rational function `omegaRatioFunc i` (`affX`, `affY`, or `1`) such that `ω_i = omegaRatioFunc i * ω_2`. -/
noncomputable def omegaRatioFunc (i : Fin 3) : Stage2.QfFuncField ℚ_[7] :=
  match i with
  | 0 => algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7])
  | 1 => algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])
  | 2 => 1

/-- Rational function `etaRatioFunc j` such that `η_j = etaRatioFunc j * ω_2`. -/
noncomputable def etaRatioFunc (j : Fin 3) : Stage2.QfFuncField ℚ_[7] :=
  let x := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7])
  let y := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])
  pEtaNum j x y 1 / (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (etaDen : ℚ_[7]) * (x + y + 1) ^ 3)

theorem ptLaurentEmb_omegaPull_eq (Q : Disk11) (m : ℤ_[7]) (i : Fin 3) :
    HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS i))) =
      ptLaurentEmb Q m (omegaRatioFunc i) *
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS 2))) := by
  let S := diskSpec Q
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  let φ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
    ofPSQ.comp ((PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])).comp (shiftPS m))
  have hz_ne : φ S.zPS ≠ 0 := disk_zPS_shift_Q7_ne_zero Q m
  fin_cases i
  · change φ (PowerSeries.C S.sign * S.xPS * S.invDQPS) =
      ptLaurentEmb Q m (omegaRatioFunc 0) * φ (PowerSeries.C S.sign * S.zPS * S.invDQPS)
    dsimp only [omegaRatioFunc]; rw [ptLaurentEmb_affX]; change _ = (φ S.xPS / φ S.zPS) * _
    simp only [map_mul]; field_simp [hz_ne]
  · change φ (PowerSeries.C S.sign * S.yPS * S.invDQPS) =
      ptLaurentEmb Q m (omegaRatioFunc 1) * φ (PowerSeries.C S.sign * S.zPS * S.invDQPS)
    dsimp only [omegaRatioFunc]; rw [ptLaurentEmb_affY]; change _ = (φ S.yPS / φ S.zPS) * _
    simp only [map_mul]; field_simp [hz_ne]
  · dsimp only [omegaRatioFunc]; rw [map_one, one_mul]; rfl

theorem map_pEtaNum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (j : Fin 3) (x y z : R) :
    f (pEtaNum j x y z) = pEtaNum j (f x) (f y) (f z) := by
  fin_cases j <;>
    simp only [pEtaNum, pEtaNum0, pEtaNum1, pEtaNum2, map_add, map_sub, map_mul, map_pow,
      map_neg, map_ofNat]

private lemma etaPull_alg {R : Type*} [Field R] (P sg ie iL idq L z eC : R)
    (hz : z ≠ 0) (hL : L ≠ 0) (he : eC ≠ 0) (hinv_e : ie * eC = 1) (hinv3 : iL ^ 3 * L ^ 3 = 1) :
    sg * ie * P * iL ^ 3 * idq = P / z ^ 4 / (eC * (L / z) ^ 3) * (sg * z * idq) := by
  field_simp [hz, hL, he]
  calc sg * ie * P * iL ^ 3 * idq * eC * L ^ 3
      = sg * (ie * eC) * (iL ^ 3 * L ^ 3) * P * idq := by ring
    _ = sg * P * idq := by rw [hinv_e, hinv3]; ring

theorem ptLaurentEmb_etaPull_eq (Q : Disk11) (m : ℤ_[7]) (j : Fin 3) :
    HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).etaPullPS j))) =
      ptLaurentEmb Q m (etaRatioFunc j) *
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec Q).omegaPullPS 2))) := by
  let S := diskSpec Q
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  let φ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
    ofPSQ.comp ((PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])).comp (shiftPS m))
  have hz_ne : φ S.zPS ≠ 0 := disk_zPS_shift_Q7_ne_zero Q m
  have hL1_inv : φ S.invL1PS * (φ S.xPS + φ S.yPS + φ S.zPS) = 1 := by
    rw [← map_add, ← map_add, ← map_mul, S.invL1PS_mul, map_one]
  have hL1_ne : φ S.xPS + φ S.yPS + φ S.zPS ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hL1_inv; exact zero_ne_one hL1_inv
  have hden_inv : (etaDen : ℚ_[7]) * (DiskSpec.invEtaDenZ7 : ℚ_[7]) = 1 := by
    have h1 := congrArg (algebraMap ℤ_[7] ℚ_[7])
      (mul_invOfToZModNeZero (etaDen : ℤ_[7]) (by rw [map_natCast]; decide))
    simpa [DiskSpec.invEtaDenZ7] using h1
  have hden_C : ptLaurentEmb Q m (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (etaDen : ℚ_[7])) =
      HahnSeries.C (etaDen : ℚ_[7]) := by
    rw [IsScalarTower.algebraMap_apply ℚ_[7] (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])]
    change ptLaurentEmb Q m (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
      (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C (etaDen : ℚ_[7])))) = _
    unfold ptLaurentEmb; dsimp only
    rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_C _ _
  have hEtaRatio : ptLaurentEmb Q m (etaRatioFunc j) =
      pEtaNum j (φ S.xPS / φ S.zPS) (φ S.yPS / φ S.zPS) 1 /
        (HahnSeries.C (etaDen : ℚ_[7]) * (φ S.xPS / φ S.zPS + φ S.yPS / φ S.zPS + 1) ^ 3) := by
    dsimp only [etaRatioFunc]
    rw [map_div₀, map_pEtaNum, map_mul, map_pow, map_add, map_add, map_one,
      ptLaurentEmb_affX, ptLaurentEmb_affY, hden_C]
    rfl
  change φ (PowerSeries.C (S.sign * DiskSpec.invEtaDenZ7) * pEtaNum j S.xPS S.yPS S.zPS * S.invL1PS ^ 3 * S.invDQPS) =
    ptLaurentEmb Q m (etaRatioFunc j) * φ (PowerSeries.C S.sign * S.zPS * S.invDQPS)
  rw [hEtaRatio]
  have hhom : pEtaNum j (φ S.xPS / φ S.zPS) (φ S.yPS / φ S.zPS) 1 =
      pEtaNum j (φ S.xPS) (φ S.yPS) (φ S.zPS) / (φ S.zPS) ^ 4 := by
    have h1 := pEtaNum_homog j (φ S.zPS) (φ S.xPS / φ S.zPS) (φ S.yPS / φ S.zPS) 1
    rw [mul_div_cancel₀ _ hz_ne, mul_div_cancel₀ _ hz_ne, mul_one] at h1
    rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero 4 hz_ne)]
  have hsum_L1 : φ S.xPS / φ S.zPS + φ S.yPS / φ S.zPS + 1 = (φ S.xPS + φ S.yPS + φ S.zPS) / φ S.zPS := by
    field_simp [hz_ne]
  have hinv_e : φ (PowerSeries.C DiskSpec.invEtaDenZ7) * HahnSeries.C (etaDen : ℚ_[7]) = 1 := by
    have h1 : φ (PowerSeries.C DiskSpec.invEtaDenZ7) = HahnSeries.C (DiskSpec.invEtaDenZ7 : ℚ_[7]) := by
      simp [φ, ofPSQ, shiftPS_C, PowerSeries.map_C]
    rw [h1, ← map_mul, mul_comm, hden_inv, map_one]
  have hdenC_ne : HahnSeries.C (Γ := ℤ) (etaDen : ℚ_[7]) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hinv_e; exact zero_ne_one hinv_e
  have hinv3 : φ S.invL1PS ^ 3 * (φ S.xPS + φ S.yPS + φ S.zPS) ^ 3 = 1 := by
    rw [← mul_pow, hL1_inv, one_pow]
  have hLHS : φ (PowerSeries.C (S.sign * DiskSpec.invEtaDenZ7) * pEtaNum j S.xPS S.yPS S.zPS * S.invL1PS ^ 3 * S.invDQPS) =
      φ (PowerSeries.C S.sign) * φ (PowerSeries.C DiskSpec.invEtaDenZ7) *
        pEtaNum j (φ S.xPS) (φ S.yPS) (φ S.zPS) * φ S.invL1PS ^ 3 * φ S.invDQPS := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pEtaNum]
  have hRHS2 : φ (PowerSeries.C S.sign * S.zPS * S.invDQPS) =
      φ (PowerSeries.C S.sign) * φ S.zPS * φ S.invDQPS := by
    rw [map_mul, map_mul]
  rw [hLHS, hRHS2, hhom, hsum_L1]
  exact etaPull_alg _ _ _ _ _ _ _ _ hz_ne hL1_ne hdenC_ne hinv_e hinv3

/-- Map `Stage2.InfPlace` to its `Disk11` (`P0, P1, P2`). -/
def infPlaceToDisk : Stage2.InfPlace → Disk11
  | .P0 => .P0
  | .P1 => .P1
  | .P2 => .P2

/-- Order of `laurentComp φ f` when `φ = X * u` (`u(0) ≠ 0`): equals `f.order`. -/
theorem laurentComp_order_eq {K : Type*} [Field K]
    (φ u : PowerSeries K) (hφ0 : PowerSeries.coeff 0 φ = 0)
    (hu0 : PowerSeries.coeff 0 u ≠ 0) (hφ : φ = PowerSeries.X * u)
    (f : LaurentSeries K) (hf : f ≠ 0) :
    (laurentComp φ hφ0 (by
      rw [hφ]; exact mul_ne_zero PowerSeries.X_ne_zero
        (fun h0 => hu0 (by rw [h0, map_zero]))) f).order = f.order := by
  have hφ_ne : φ ≠ 0 := by
    rw [hφ]; exact mul_ne_zero PowerSeries.X_ne_zero (fun h0 => hu0 (by rw [h0, map_zero]))
  let k : ℤ := f.order
  let G : PowerSeries K := laurentToPS (HahnSeries.single (-k) 1 * f)
  have hG0 : PowerSeries.coeff 0 G ≠ 0 := by
    simp only [G, laurentToPS, PowerSeries.coeff_mk, HahnSeries.coeff_single_mul, one_mul,
      sub_neg_eq_add]
    rw [show (↑(0 : ℕ) : ℤ) + k = k by simp]
    exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hf).symm
  have hf_eq : f = HahnSeries.single k 1 * HahnSeries.ofPowerSeries ℤ K G := by
    have hnn : ∀ n : ℤ, n < 0 → (HahnSeries.single (-k) (1 : K) * f).coeff n = 0 := fun n hn => by
      simp only [HahnSeries.coeff_single_mul, one_mul]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    rw [ofPS_laurentToPS_of_nonneg _ hnn, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel,
      mul_one, HahnSeries.single_zero_one, one_mul]
  have hcomp_s : laurentComp φ hφ0 hφ_ne (HahnSeries.single k (1 : K)) =
      (HahnSeries.ofPowerSeries ℤ K φ) ^ k := by
    have h1 : HahnSeries.single k (1 : K) = (HahnSeries.single (1 : ℤ) 1) ^ k := by
      cases k with
      | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, HahnSeries.single_pow]; simp
      | negSucc n =>
        rw [zpow_negSucc, HahnSeries.single_pow]
        apply eq_inv_of_mul_eq_one_left
        rw [HahnSeries.single_mul_single]
        have h0 : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 := by omega
        rw [nsmul_eq_mul, mul_one, one_pow, mul_one, h0, HahnSeries.single_zero_one]
    rw [h1, map_zpow₀, laurentComp_single_one]
  have hφ_ord : (HahnSeries.ofPowerSeries ℤ K φ).order = 1 := by
    rw [hφ, map_mul, HahnSeries.ofPowerSeries_X]
    have huL : HahnSeries.ofPowerSeries ℤ K u ≠ 0 := fun h0 =>
      hu0 (by have := ofPS_injective (h0.trans (map_zero _).symm); rw [this, map_zero])
    rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) huL,
      HahnSeries.order_single one_ne_zero]
    have hu_ord : (HahnSeries.ofPowerSeries ℤ K u).order = 0 := by
      apply le_antisymm
      · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [ofPS_coeff_zero]; exact hu0)
      · exact ofPS_order_nonneg u
    rw [hu_ord, add_zero]
  have hGcomp_ord : (HahnSeries.ofPowerSeries ℤ K (psComp G φ)).order = 0 := by
    have hc0 : PowerSeries.coeff 0 (psComp G φ) = PowerSeries.coeff 0 G := by
      simp [coeff_psComp]
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [ofPS_coeff_zero, hc0]; exact hG0)
    · exact ofPS_order_nonneg _
  have hGcomp_ne : HahnSeries.ofPowerSeries ℤ K (psComp G φ) ≠ 0 := fun h0 =>
    hG0 (by have := congrArg (fun s : LaurentSeries K => s.coeff 0) h0; rw [ofPS_coeff_zero, HahnSeries.coeff_zero] at this; simpa [coeff_psComp] using this)
  have hφL : HahnSeries.ofPowerSeries ℤ K φ ≠ 0 := fun h0 => hφ_ne (ofPS_injective (by rwa [map_zero]))
  have hpow_ord : ∀ (a : LaurentSeries K) (ha : a ≠ 0) (z : ℤ), (a ^ z).order = z * a.order := by
    intro a ha z
    have hnat : ∀ n : ℕ, (a ^ n).order = (n : ℤ) * a.order := fun n => by
      induction n with
      | zero => simp [HahnSeries.order_one]
      | succ m ih => rw [pow_succ, HahnSeries.order_mul (pow_ne_zero m ha) ha, ih]; push_cast; ring
    cases z with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n
    | negSucc n =>
      rw [zpow_negSucc]
      have h1 : (a ^ (n + 1)) * (a ^ (n + 1))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ha)
      have ho := congrArg HahnSeries.order h1
      rw [HahnSeries.order_mul (pow_ne_zero _ ha) (inv_ne_zero (pow_ne_zero _ ha)), HahnSeries.order_one,
        hnat (n + 1)] at ho
      have hns : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := rfl
      rw [hns]; linarith
  nth_rw 1 [hf_eq]
  rw [map_mul, hcomp_s, laurentComp_ofPS,
    HahnSeries.order_mul (zpow_ne_zero k hφL) hGcomp_ne, hpow_ord _ hφL k, hφ_ord, hGcomp_ord]
  change k * 1 + 0 = k; ring

private lemma coeff_two_mul_Q7 (k : ℕ) (f : PowerSeries ℚ_[7]) :
    PowerSeries.coeff k ((2 : PowerSeries ℚ_[7]) * f) = 2 * PowerSeries.coeff k f := by
  rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]

private lemma coeff_three_mul_Q7 (k : ℕ) (f : PowerSeries ℚ_[7]) :
    PowerSeries.coeff k ((3 : PowerSeries ℚ_[7]) * f) = 3 * PowerSeries.coeff k f := by
  rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]

/-- **Infinity Residue Matching (`P0, P1, P2` at `m = 0`)**:
For every `p : Stage2.InfPlace` and `H : QfFuncField ℚ_[7]`, the `ptLaurentEmb` residue of
`H * ω_2` equals `(Stage2.infEmb ℚ_[7] p (H / Q_X_func)).coeff 1`! -/
theorem ptLaurentEmb_inf_res_eq_infEmb (p : Stage2.InfPlace) (H : Stage2.QfFuncField ℚ_[7]) :
    (ptLaurentEmb (infPlaceToDisk p) 0 H *
      HahnSeries.ofPowerSeries ℤ ℚ_[7]
        (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) ((diskSpec (infPlaceToDisk p)).omegaPullPS 2))).coeff (-1) =
    (Stage2.infEmb ℚ_[7] p (H / Stage2.Q_X_func ℚ_[7])).coeff 1 := by
  let Q := infPlaceToDisk p
  let S := diskSpec Q
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  let xQ : PowerSeries ℚ_[7] := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.xPS
  let yQ : PowerSeries ℚ_[7] := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.yPS
  let zQ : PowerSeries ℚ_[7] := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.zPS
  -- Step 1: Exhibit `φ = X * u` (`u(0) ≠ 0`) with `φ * yQ = zQ` and `ord(xQ / zQ) = (infAlpha p).order`!
  have hphi_ex : ∃ (φ u : PowerSeries ℚ_[7]),
      PowerSeries.coeff 0 φ = 0 ∧ PowerSeries.coeff 0 u ≠ 0 ∧ φ = PowerSeries.X * u ∧
      ofPSQ φ * ofPSQ yQ = ofPSQ zQ ∧
      (ofPSQ xQ / ofPSQ zQ).order = (Stage2.infAlpha ℚ_[7] p).order := by
    cases p with
    | P0 =>
      -- `S = diskSpec .P0`: `xQ = 1`, `yQ = X`, `zQ = w(X)` with `w_0 = 0, w_1 = 0, w_2 = 1`!
      have hxQ : xQ = 1 := by simp [xQ, S, Q, infPlaceToDisk, diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
      have hyQ : yQ = PowerSeries.X := by simp [yQ, S, Q, infPlaceToDisk, diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
      have hQ0 : qfPoly (1 : PowerSeries ℚ_[7]) PowerSeries.X zQ = 0 := by
        have h1 := congrArg (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])) S.qfPoly_PS
        rw [Stage2.map_qfPoly, map_zero] at h1
        rwa [show PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.xPS = 1 from hxQ,
          show PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.yPS = PowerSeries.X from hyQ] at h1
      have hz0 : PowerSeries.coeff 0 zQ = 0 := by
        have h1 : PowerSeries.coeff 0 (diskSpec .P0).zPS = 0 := (diskSpec .P0).coeff0_coords.2.2
        simp [zQ, S, Q, infPlaceToDisk, h1]
      have hmul0 : ∀ (a b : PowerSeries ℚ_[7]), PowerSeries.coeff 0 a = 0 → PowerSeries.coeff 0 b = 0 →
          PowerSeries.coeff 1 (a * b) = 0 := fun a b ha hb => by
        rw [ps_coeff_mul_eq_sum]
        simp [Finset.sum_range_succ, ha, hb]
      have hz1 : PowerSeries.coeff 1 zQ = 0 := by
        have hX0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℚ_[7]) = 0 := by simp
        have hX2_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 2) = 0 := by
          rw [sq]; exact hmul0 _ _ hX0 hX0
        have hz2_1 : PowerSeries.coeff 1 (zQ ^ 2) = 0 := by rw [sq]; exact hmul0 _ _ hz0 hz0
        have hX3_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 3) = 0 := by
          rw [pow_succ]; exact hmul0 _ _ (by rw [sq, PowerSeries.coeff_mul]; simp [hX0]) hX0
        have hXz2_1 : PowerSeries.coeff 1 (PowerSeries.X * zQ ^ 2) = 0 :=
          hmul0 _ _ hX0 (by rw [sq, PowerSeries.coeff_mul]; simp [hz0])
        have hz3_1 : PowerSeries.coeff 1 (zQ ^ 3) = 0 := by
          rw [pow_succ]; exact hmul0 _ _ (by rw [sq, PowerSeries.coeff_mul]; simp [hz0]) hz0
        have hX2z2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * zQ ^ 2) = 0 :=
          hmul0 _ _ (by rw [sq, PowerSeries.coeff_mul]; simp [hX0]) (by rw [sq, PowerSeries.coeff_mul]; simp [hz0])
        have hXz3_1 : PowerSeries.coeff 1 (PowerSeries.X * zQ ^ 3) = 0 :=
          hmul0 _ _ hX0 (by rw [pow_succ, PowerSeries.coeff_mul]; simp [hz0])
        have hz4_1 : PowerSeries.coeff 1 (zQ ^ 4) = 0 := by
          rw [pow_succ]; exact hmul0 _ _ (by rw [pow_succ, PowerSeries.coeff_mul]; simp [hz0]) hz0
        have hc1' := congrArg (PowerSeries.coeff 1) hQ0
        simp only [qfPoly, one_pow, one_mul, mul_assoc, map_add, map_sub, map_zero,
          coeff_two_mul_Q7, coeff_three_mul_Q7,
          hX2_1, hz2_1, hX3_1, hXz2_1, hz3_1, hX2z2_1, hXz3_1, hz4_1] at hc1'
        linear_combination hc1'
      have hz2 : PowerSeries.coeff 2 zQ = 1 := by
        have h01 : ∀ (a b : PowerSeries ℚ_[7]),
            PowerSeries.coeff 0 a = 0 → PowerSeries.coeff 1 a = 0 →
            PowerSeries.coeff 0 b = 0 → PowerSeries.coeff 2 (a * b) = 0 := fun a b ha0 ha1 hb0 => by
          rw [ps_coeff_mul_eq_sum]
          simp [Finset.sum_range_succ, ha0, ha1, hb0]
        have hX0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℚ_[7]) = 0 := by simp
        have hX2_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 2) = 0 := by
          rw [sq, PowerSeries.coeff_mul]; simp [hX0]
        have hX2_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 2) = 0 := by
          rw [sq]; exact hmul0 _ _ hX0 hX0
        have hz2_0 : PowerSeries.coeff 0 (zQ ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp [hz0]
        have hz2_1 : PowerSeries.coeff 1 (zQ ^ 2) = 0 := by rw [sq]; exact hmul0 _ _ hz0 hz0
        have hz2_2 : PowerSeries.coeff 2 (zQ ^ 2) = 0 := by rw [sq]; exact h01 _ _ hz0 hz1 hz0
        have hX3_2 : PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 3) = 0 := by
          rw [pow_succ]; exact h01 _ _ hX2_0 hX2_1 hX0
        have hXz2_2 : PowerSeries.coeff 2 (PowerSeries.X * zQ ^ 2) = 0 := by
          rw [mul_comm]; exact h01 _ _ hz2_0 hz2_1 hX0
        have hz3_2 : PowerSeries.coeff 2 (zQ ^ 3) = 0 := by rw [pow_succ]; exact h01 _ _ hz2_0 hz2_1 hz0
        have hX2z2_2 : PowerSeries.coeff 2 (PowerSeries.X ^ 2 * zQ ^ 2) = 0 := h01 _ _ hX2_0 hX2_1 hz2_0
        have hXz3_2 : PowerSeries.coeff 2 (PowerSeries.X * zQ ^ 3) = 0 := by
          rw [mul_comm]; exact h01 _ _ (by rw [pow_succ, PowerSeries.coeff_mul]; simp [hz0])
            (by rw [pow_succ]; exact hmul0 _ _ hz2_0 hz0) hX0
        have hz4_2 : PowerSeries.coeff 2 (zQ ^ 4) = 0 := by
          rw [pow_succ]; exact h01 _ _ (by rw [pow_succ, PowerSeries.coeff_mul]; simp [hz0])
            (by rw [pow_succ]; exact hmul0 _ _ hz2_0 hz0) hz0
        have hX2_2 : PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 2) = 1 := by
          rw [PowerSeries.coeff_X_pow]; simp
        have hc2 := congrArg (PowerSeries.coeff 2) hQ0
        simp only [qfPoly, one_pow, one_mul, mul_assoc, map_add, map_sub, map_zero,
          coeff_two_mul_Q7, coeff_three_mul_Q7,
          hX2_2, hz2_2, hX3_2, hXz2_2, hz3_2, hX2z2_2, hXz3_2, hz4_2] at hc2
        linear_combination hc2
      let u : PowerSeries ℚ_[7] := PowerSeries.mk fun n => PowerSeries.coeff (n + 2) zQ
      have hu0 : PowerSeries.coeff 0 u = 1 := by simp [u, hz2]
      have hz_eq : zQ = PowerSeries.X ^ 2 * u := by
        apply PowerSeries.ext; intro n
        rw [PowerSeries.coeff_X_pow_mul']
        cases n with
        | zero => simp [hz0]
        | succ m =>
          cases m with
          | zero => simp [hz1]
          | succ k => simp [u]
      refine ⟨PowerSeries.X * u, u, by simp, by rw [hu0]; exact one_ne_zero, rfl, ?_, ?_⟩
      · rw [hyQ, ← map_mul, hz_eq]; ring_nf
      · rw [Stage2.infAlpha_order_P0, hxQ, map_one, hz_eq, map_mul, map_pow, HahnSeries.ofPowerSeries_X,
          HahnSeries.single_pow, one_div]
        have huL_ne : ofPSQ u ≠ 0 := fun h0 => one_ne_zero (by
          have := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0
          rw [ofPS_coeff_zero, HahnSeries.coeff_zero, hu0] at this; exact this)
        have huL_ord : (ofPSQ u).order = 0 := le_antisymm
          (HahnSeries.order_le_of_coeff_ne_zero (by rw [ofPS_coeff_zero, hu0]; exact one_ne_zero))
          (ofPS_order_nonneg u)
        have hs_ne : HahnSeries.single (2 : ℤ) (1 : ℚ_[7]) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
        have hmul_ne : HahnSeries.single (2 : ℤ) (1 : ℚ_[7]) * ofPSQ u ≠ 0 := mul_ne_zero hs_ne huL_ne
        have h1 := congrArg HahnSeries.order (mul_inv_cancel₀ hmul_ne)
        rw [HahnSeries.order_mul hmul_ne (inv_ne_zero hmul_ne), HahnSeries.order_mul hs_ne huL_ne,
          HahnSeries.order_single one_ne_zero, huL_ord, HahnSeries.order_one] at h1
        have hsm : HahnSeries.single (2 • (1 : ℤ)) ((1 : ℚ_[7]) ^ 2) = HahnSeries.single (2 : ℤ) 1 := by simp
        rw [hsm]; linarith
    | P1 =>
      -- `S = diskSpec .P1`: `xQ = w(X)` (`w_0 = 0, w_1 = 0, w_2 = -1`), `yQ = 1`, `zQ = X`, `φ = X`!
      have hyQ : yQ = 1 := by simp [yQ, S, Q, infPlaceToDisk, diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
      have hzQ : zQ = PowerSeries.X := by simp [zQ, S, Q, infPlaceToDisk, diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW]
      have hx0 : PowerSeries.coeff 0 xQ = 0 := by
        have h1 : PowerSeries.coeff 0 (diskSpec .P1).xPS = 0 := (diskSpec .P1).coeff0_coords.1
        simp [xQ, S, Q, infPlaceToDisk, h1]
      have hx1 : PowerSeries.coeff 1 xQ = 0 := by
        have hQ0 : qfPoly xQ (1 : PowerSeries ℚ_[7]) PowerSeries.X = 0 := by
          have h1 := congrArg (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])) S.qfPoly_PS
          rw [Stage2.map_qfPoly, map_zero] at h1
          rwa [show PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.yPS = 1 from hyQ,
            show PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.zPS = PowerSeries.X from hzQ] at h1
        have hmul0 : ∀ (a b : PowerSeries ℚ_[7]), PowerSeries.coeff 0 a = 0 → PowerSeries.coeff 0 b = 0 →
            PowerSeries.coeff 1 (a * b) = 0 := fun a b ha hb => by
          rw [ps_coeff_mul_eq_sum]
          simp [Finset.sum_range_succ, ha, hb]
        have hX0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℚ_[7]) = 0 := by simp
        have hc1 := congrArg (PowerSeries.coeff 1) hQ0
        have hx2_0 : PowerSeries.coeff 0 (xQ ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp [hx0]
        have hx3_0 : PowerSeries.coeff 0 (xQ ^ 3) = 0 := by rw [pow_succ, PowerSeries.coeff_mul]; simp [hx0]
        have hX2_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp [hX0]
        have hX3_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 3) = 0 := by rw [pow_succ, PowerSeries.coeff_mul]; simp
        simp only [qfPoly, one_pow, one_mul, mul_one, mul_assoc, map_add, map_sub, map_zero,
          coeff_two_mul_Q7, coeff_three_mul_Q7,
          hmul0 _ _ hx3_0 hX0,
          show PowerSeries.coeff 1 (xQ ^ 2) = 0 from by rw [sq]; exact hmul0 _ _ hx0 hx0,
          hmul0 _ _ hx2_0 hX2_0, hmul0 _ _ hx0 hX2_0, hmul0 _ _ hx0 hX3_0,
          show PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 2) = 0 from by rw [sq]; exact hmul0 _ _ hX0 hX0,
          show PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 3) = 0 from by rw [pow_succ]; exact hmul0 _ _ hX2_0 hX0,
          show PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 4) = 0 from by rw [pow_succ]; exact hmul0 _ _ hX3_0 hX0] at hc1
        linear_combination hc1
      have hx2 : PowerSeries.coeff 2 xQ = -1 := by
        have hQ0 : qfPoly xQ (1 : PowerSeries ℚ_[7]) PowerSeries.X = 0 := by
          have h1 := congrArg (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])) S.qfPoly_PS
          rw [Stage2.map_qfPoly, map_zero] at h1
          rwa [show PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.yPS = 1 from hyQ,
            show PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.zPS = PowerSeries.X from hzQ] at h1
        have h01 : ∀ (a b : PowerSeries ℚ_[7]),
            PowerSeries.coeff 0 a = 0 → PowerSeries.coeff 1 a = 0 →
            PowerSeries.coeff 0 b = 0 → PowerSeries.coeff 2 (a * b) = 0 := fun a b ha0 ha1 hb0 => by
          rw [ps_coeff_mul_eq_sum]
          simp [Finset.sum_range_succ, ha0, ha1, hb0]
        have hmul0 : ∀ (a b : PowerSeries ℚ_[7]), PowerSeries.coeff 0 a = 0 → PowerSeries.coeff 0 b = 0 →
            PowerSeries.coeff 1 (a * b) = 0 := fun a b ha hb => by
          rw [ps_coeff_mul_eq_sum]
          simp [Finset.sum_range_succ, ha, hb]
        have hX0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℚ_[7]) = 0 := by simp
        have hx2_0 : PowerSeries.coeff 0 (xQ ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp [hx0]
        have hx2_1 : PowerSeries.coeff 1 (xQ ^ 2) = 0 := by rw [sq]; exact hmul0 _ _ hx0 hx0
        have hx3_0 : PowerSeries.coeff 0 (xQ ^ 3) = 0 := by rw [pow_succ, PowerSeries.coeff_mul]; simp [hx0]
        have hx3_1 : PowerSeries.coeff 1 (xQ ^ 3) = 0 := by rw [pow_succ]; exact hmul0 _ _ hx2_0 hx0
        have hX2_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp [hX0]
        have hX2_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 2) = 0 := by rw [sq]; exact hmul0 _ _ hX0 hX0
        have hX3_0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 3) = 0 := by rw [pow_succ, PowerSeries.coeff_mul]; simp
        have hX3_1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 3) = 0 := by rw [pow_succ]; exact hmul0 _ _ hX2_0 hX0
        have hX2_2 : PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 2) = 1 := by rw [PowerSeries.coeff_X_pow]; simp
        have hc2 := congrArg (PowerSeries.coeff 2) hQ0
        simp only [qfPoly, one_pow, one_mul, mul_one, mul_assoc, map_add, map_sub, map_zero,
          coeff_two_mul_Q7, coeff_three_mul_Q7,
          h01 _ _ hx3_0 hx3_1 hX0,
          show PowerSeries.coeff 2 (xQ ^ 2) = 0 from by rw [sq]; exact h01 _ _ hx0 hx1 hx0,
          h01 _ _ hx2_0 hx2_1 hX2_0, h01 _ _ hx0 hx1 hX2_0, h01 _ _ hx0 hx1 hX3_0,
          hX2_2,
          show PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 3) = 0 from by rw [pow_succ]; exact h01 _ _ hX2_0 hX2_1 hX0,
          show PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℚ_[7]) ^ 4) = 0 from by rw [pow_succ]; exact h01 _ _ hX3_0 hX3_1 hX0] at hc2
        linear_combination hc2
      refine ⟨PowerSeries.X, 1, by simp, by simp, by simp, by rw [hyQ, hzQ, map_one, mul_one], ?_⟩
      rw [Stage2.infAlpha_order_P1, hzQ, HahnSeries.ofPowerSeries_X]
      have hx_ne : ofPSQ xQ ≠ 0 := fun h0 => by
        have := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 2) h0
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ofPS_coeff_nat, HahnSeries.coeff_zero, hx2] at this; norm_num at this
      have hx_ord : (ofPSQ xQ).order = 2 := by
        apply le_antisymm
        · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ofPS_coeff_nat, hx2]; norm_num)
        · by_contra hlt; push Not at hlt
          have hne0 := HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hx_ne).symm
          cases ho : (ofPSQ xQ).order with
          | ofNat n =>
            rw [ho, Int.ofNat_eq_natCast] at hlt hne0
            rw [ofPS_coeff_nat] at hne0
            have : n = 0 ∨ n = 1 := by omega
            rcases this with rfl | rfl <;> exact hne0 ‹_›
          | negSucc n =>
            rw [ho] at hne0; exact hne0 (ofPS_coeff_neg _ (by omega))
      have hs_ne : HahnSeries.single (1 : ℤ) (1 : ℚ_[7]) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
      rw [div_eq_mul_inv, HahnSeries.order_mul hx_ne (inv_ne_zero hs_ne), hx_ord]
      have hinv : (HahnSeries.single (1 : ℤ) (1 : ℚ_[7]))⁻¹ = HahnSeries.single (-1 : ℤ) 1 := by
        apply inv_eq_of_mul_eq_one_right; rw [HahnSeries.single_mul_single]; simp [HahnSeries.single_zero_one]
      rw [hinv, HahnSeries.order_single one_ne_zero]; ring
    | P2 =>
      -- `S = diskSpec .P2`: `xQ = 1`, `yQ = 1 + X`, `zQ = w(X)` (`w_0 = 0, w_1 = -1`)!
      have hxQ : xQ = 1 := by simp [xQ, S, Q, infPlaceToDisk, diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
      have hyQ : yQ = 1 + PowerSeries.X := by simp [yQ, S, Q, infPlaceToDisk, diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
      have hz0 : PowerSeries.coeff 0 zQ = 0 := by
        have h1 : PowerSeries.coeff 0 (diskSpec .P2).zPS = 0 := (diskSpec .P2).coeff0_coords.2.2
        simp [zQ, S, Q, infPlaceToDisk, h1]
      have hz1 : PowerSeries.coeff 1 zQ = -1 := by
        have hQ0 : qfPoly (1 : PowerSeries ℚ_[7]) (1 + PowerSeries.X) zQ = 0 := by
          have h1 := congrArg (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])) S.qfPoly_PS
          rw [Stage2.map_qfPoly, map_zero] at h1
          rwa [show PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.xPS = 1 from hxQ,
            show PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.yPS = 1 + PowerSeries.X from hyQ] at h1
        have hmul0 : ∀ (a b : PowerSeries ℚ_[7]), PowerSeries.coeff 0 a = 0 → PowerSeries.coeff 0 b = 0 →
            PowerSeries.coeff 1 (a * b) = 0 := fun a b ha hb => by
          rw [ps_coeff_mul_eq_sum]
          simp [Finset.sum_range_succ, ha, hb]
        have hz2_0 : PowerSeries.coeff 0 (zQ ^ 2) = 0 := by rw [sq, PowerSeries.coeff_mul]; simp [hz0]
        have hz2_1 : PowerSeries.coeff 1 (zQ ^ 2) = 0 := by rw [sq]; exact hmul0 _ _ hz0 hz0
        have hz3_0 : PowerSeries.coeff 0 (zQ ^ 3) = 0 := by rw [pow_succ, PowerSeries.coeff_mul]; simp [hz0]
        have hz3_1 : PowerSeries.coeff 1 (zQ ^ 3) = 0 := by rw [pow_succ]; exact hmul0 _ _ hz2_0 hz0
        have hz4_1 : PowerSeries.coeff 1 (zQ ^ 4) = 0 := by rw [pow_succ]; exact hmul0 _ _ hz3_0 hz0
        have hmul_z2 : ∀ f : PowerSeries ℚ_[7], PowerSeries.coeff 1 (f * zQ ^ 2) = 0 := fun f => by
          rw [ps_coeff_mul_eq_sum]
          simp [Finset.sum_range_succ, hz2_0, hz2_1]
        have hmul_z3 : ∀ f : PowerSeries ℚ_[7], PowerSeries.coeff 1 (f * zQ ^ 3) = 0 := fun f => by
          rw [ps_coeff_mul_eq_sum]
          simp [Finset.sum_range_succ, hz3_0, hz3_1]
        have hy2_1 : PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries ℚ_[7]) ^ 2) = 2 := by
          rw [sq, add_mul, mul_add, mul_add]; simp [PowerSeries.coeff_X, PowerSeries.coeff_one]; norm_num
        have hy3_1 : PowerSeries.coeff 1 ((1 + PowerSeries.X : PowerSeries ℚ_[7]) ^ 3) = 3 := by
          have : (1 + PowerSeries.X : PowerSeries ℚ_[7]) ^ 3 =
              1 + PowerSeries.C 3 * PowerSeries.X + PowerSeries.C 3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
            simp only [map_ofNat]; ring
          rw [this]; simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        have hc1 := congrArg (PowerSeries.coeff 1) hQ0
        simp only [qfPoly, one_pow, one_mul, mul_assoc, map_add, map_sub, map_zero,
          coeff_two_mul_Q7, coeff_three_mul_Q7,
          hy2_1, hy3_1, hmul_z2, hz3_1, hmul_z3, hz4_1] at hc1
        linear_combination hc1
      let uz : PowerSeries ℚ_[7] := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) zQ
      have huz0 : PowerSeries.coeff 0 uz = -1 := by simp [uz, hz1]
      have hz_eq : zQ = PowerSeries.X * uz := by
        apply PowerSeries.ext; intro n
        cases n with
        | zero => simp [hz0]
        | succ k => simp [uz, PowerSeries.coeff_succ_X_mul]
      have hy_u : IsUnit yQ := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hyQ]; simp)
      let yInv : PowerSeries ℚ_[7] := hy_u.unit⁻¹.1
      have hy_inv : yInv * yQ = 1 := hy_u.val_inv_mul
      have hyInv0 : PowerSeries.coeff 0 yInv = 1 := by
        have h0 := congrArg (PowerSeries.coeff 0) hy_inv
        rw [ps_coeff_mul_eq_sum, hyQ] at h0
        simpa [PowerSeries.coeff_one, PowerSeries.coeff_X] using h0
      let u : PowerSeries ℚ_[7] := uz * yInv
      have hu0 : PowerSeries.coeff 0 u = -1 := by
        rw [ps_coeff_mul_eq_sum]
        simp [huz0, hyInv0]
      refine ⟨PowerSeries.X * u, u, by simp, by rw [hu0]; norm_num, rfl, ?_, ?_⟩
      · rw [← map_mul, show PowerSeries.X * u * yQ = PowerSeries.X * uz * (yInv * yQ) by dsimp only [u]; ring,
          hy_inv, mul_one, hz_eq]
      · rw [Stage2.infAlpha_order_P2, hxQ, map_one, hz_eq, map_mul, HahnSeries.ofPowerSeries_X, one_div]
        have huz_ne : ofPSQ uz ≠ 0 := fun h0 => by
          have := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0
          rw [ofPS_coeff_zero, HahnSeries.coeff_zero, huz0] at this; norm_num at this
        have huz_ord : (ofPSQ uz).order = 0 := le_antisymm
          (HahnSeries.order_le_of_coeff_ne_zero (by rw [ofPS_coeff_zero, huz0]; norm_num))
          (ofPS_order_nonneg uz)
        have hs_ne : HahnSeries.single (1 : ℤ) (1 : ℚ_[7]) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
        have hmul_ne : HahnSeries.single (1 : ℤ) (1 : ℚ_[7]) * ofPSQ uz ≠ 0 := mul_ne_zero hs_ne huz_ne
        have h1 := congrArg HahnSeries.order (mul_inv_cancel₀ hmul_ne)
        rw [HahnSeries.order_mul hmul_ne (inv_ne_zero hmul_ne), HahnSeries.order_mul hs_ne huz_ne,
          HahnSeries.order_single one_ne_zero, huz_ord, HahnSeries.order_one] at h1
        linarith
  rcases hphi_ex with ⟨φ, u, hφ0, hu0, hφ_eq, hφ_yz, hord_x⟩
  have hφ_ne : φ ≠ 0 := by
    rw [hφ_eq]; exact mul_ne_zero PowerSeries.X_ne_zero (fun h0 => hu0 (by rw [h0, map_zero]))
  have hφL_ne : ofPSQ φ ≠ 0 := fun h0 => hφ_ne (ofPS_injective (by rwa [map_zero]))
  have hzL_ne : ofPSQ zQ ≠ 0 := by
    simpa [zQ, S, ofPSQ, shiftPS_zero] using disk_zPS_shift_Q7_ne_zero Q 0
  have hy_eq_inv : ptLaurentEmb Q 0 (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) =
      (ofPSQ φ)⁻¹ := by
    rw [ptLaurentEmb_affY, shiftPS_zero, shiftPS_zero]
    change ofPSQ yQ / ofPSQ zQ = (ofPSQ φ)⁻¹
    rw [← hφ_yz]
    have hyL_ne : ofPSQ yQ ≠ 0 := fun h0 => hzL_ne (by rw [← hφ_yz, h0, mul_zero])
    field_simp [hφL_ne, hyL_ne]
  -- Step 2: Show `ptLaurentEmb Q 0 = (laurentComp φ).comp (Stage2.infEmb ℚ_[7] p)`!
  have hemb_eq : ptLaurentEmb Q 0 = (laurentComp φ hφ0 hφ_ne).comp (Stage2.infEmb ℚ_[7] p) := by
    have hrf_eq : ∀ r : RatFunc ℚ_[7],
        ptLaurentEmb Q 0 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) r) =
          laurentComp φ hφ0 hφ_ne (Stage2.infEmb ℚ_[7] p (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) r)) := by
      have hpoly : ∀ q : Polynomial ℚ_[7],
          ptLaurentEmb Q 0 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q)) =
            laurentComp φ hφ0 hφ_ne (Stage2.infEmb ℚ_[7] p (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
              (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q))) := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q1 q2 ih1 ih2 => simp only [map_add, ih1, ih2]
        | monomial k a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp only [map_mul, map_pow]
          have hC : ptLaurentEmb Q 0 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
                (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C a))) =
              laurentComp φ hφ0 hφ_ne (Stage2.infEmb ℚ_[7] p (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
                (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C a)))) := by
            have h1 : ptLaurentEmb Q 0 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
                (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C a))) = HahnSeries.C a := by
              unfold ptLaurentEmb; dsimp only
              rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_C _ _
            have h2 : Stage2.infEmb ℚ_[7] p (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
                (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C a))) = HahnSeries.C a := by
              rw [Stage2.infEmb_of, Stage2.ratFuncToLaurent_algebraMap]
              simp [Stage2.polyToLaurentInfty]
            rw [h1, h2, laurentComp_C]
          have hX : ptLaurentEmb Q 0 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
                (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X)) =
              laurentComp φ hφ0 hφ_ne (Stage2.infEmb ℚ_[7] p (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
                (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X))) := by
            have h1 : AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])
                (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) Polynomial.X) =
                algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]) := by
              exact (Stage2.affToFuncField_of ℚ_[7] Polynomial.X).symm
            rw [h1, hy_eq_inv, Stage2.infEmb_affY, Stage2.laurentTInv, laurentComp_single_neg_one]
          rw [hC, hX]
      intro r
      rcases IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℚ_[7])) r with ⟨⟨q, s⟩, rfl⟩
      dsimp only
      have hmk : IsLocalization.mk' (RatFunc ℚ_[7]) q s =
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) q /
          algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (s : Polynomial ℚ_[7]) :=
        IsFractionRing.mk'_eq_div (A := Polynomial ℚ_[7]) (K := RatFunc ℚ_[7]) s
      rw [hmk]
      simp only [map_div₀, hpoly]
    have hroot_eq : ptLaurentEmb Q 0 (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) =
        laurentComp φ hφ0 hφ_ne (Stage2.infEmb ℚ_[7] p (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7]))) := by
      let x1 := ptLaurentEmb Q 0 (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7]))
      have hx1_def : x1 = ofPSQ xQ / ofPSQ zQ := by
        dsimp only [x1]
        have hr : AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7]) =
            algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]) :=
          (Stage2.affToFuncField_root ℚ_[7]).symm
        rw [hr, ptLaurentEmb_affX, shiftPS_zero, shiftPS_zero]
      have hroot_poly : Polynomial.eval x1 ((Stage2.qfPolyY_ratFunc ℚ_[7]).map
          ((laurentComp φ hφ0 hφ_ne).comp (Stage2.ratFuncToLaurent ℚ_[7]))) = 0 := by
        have h0 : Polynomial.eval₂ (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]))
            (AdjoinRoot.root (Stage2.qfPolyY_ratFunc ℚ_[7])) (Stage2.qfPolyY_ratFunc ℚ_[7]) = 0 :=
          AdjoinRoot.eval₂_root _
        have h1 := congrArg (ptLaurentEmb Q 0) h0
        rw [Polynomial.hom_eval₂, map_zero] at h1
        have hcomp : (ptLaurentEmb Q 0).comp (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7])) =
            (laurentComp φ hφ0 hφ_ne).comp (Stage2.ratFuncToLaurent ℚ_[7]) := by
          apply RingHom.ext; intro r
          change ptLaurentEmb Q 0 (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) r) =
            laurentComp φ hφ0 hφ_ne (Stage2.ratFuncToLaurent ℚ_[7] r)
          rw [hrf_eq r, Stage2.infEmb_of]
        rw [hcomp] at h1
        rwa [Polynomial.eval_map]
      -- Factor `(qfPolyY_ratFunc).map (ratFuncToLaurent)` into 3 linear factors `(X - α0)(X - α1)(X - α2)`!
      have hfac0 : (Stage2.qfPolyY_ratFunc ℚ_[7]).map (Stage2.ratFuncToLaurent ℚ_[7]) =
          (Polynomial.X - Polynomial.C (Stage2.infAlpha ℚ_[7] .P0)) *
          (Polynomial.X - Polynomial.C (Stage2.infAlpha ℚ_[7] .P1)) *
          (Polynomial.X - Polynomial.C (Stage2.infAlpha ℚ_[7] .P2)) := by
        set P : Polynomial (LaurentSeries ℚ_[7]) := (Stage2.qfPolyY_ratFunc ℚ_[7]).map (Stage2.ratFuncToLaurent ℚ_[7])
        set α0 := Stage2.infAlpha ℚ_[7] .P0
        set α1 := Stage2.infAlpha ℚ_[7] .P1
        set α2 := Stage2.infAlpha ℚ_[7] .P2
        have hP_mon : P.Monic := (Stage2.qfPolyY_ratFunc_monic ℚ_[7]).map _
        have hP_deg : P.natDegree = 3 := by
          rw [Polynomial.natDegree_map_eq_of_injective (Stage2.ratFuncToLaurent ℚ_[7]).injective]
          exact Stage2.qfPolyY_ratFunc_natDegree ℚ_[7]
        have hr0 : P.IsRoot α0 := by rw [Polynomial.IsRoot, Polynomial.eval_map]; exact Stage2.infAlpha_is_root ℚ_[7] .P0
        have hr1 : P.IsRoot α1 := by rw [Polynomial.IsRoot, Polynomial.eval_map]; exact Stage2.infAlpha_is_root ℚ_[7] .P1
        have hr2 : P.IsRoot α2 := by rw [Polynomial.IsRoot, Polynomial.eval_map]; exact Stage2.infAlpha_is_root ℚ_[7] .P2
        have h01 : α0 ≠ α1 := fun h => by have := Stage2.infAlpha_injective ℚ_[7] h; cases this
        have h02 : α0 ≠ α2 := fun h => by have := Stage2.infAlpha_injective ℚ_[7] h; cases this
        have h12 : α1 ≠ α2 := fun h => by have := Stage2.infAlpha_injective ℚ_[7] h; cases this
        obtain ⟨q0, hq0⟩ := Polynomial.dvd_iff_isRoot.mpr hr0
        have hr1' : q0.IsRoot α1 := by
          have := hr1; rw [Polynomial.IsRoot, hq0, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C] at this
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h01.symm)
        obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hr1'
        have hr2' : q1.IsRoot α2 := by
          have := hr2; rw [Polynomial.IsRoot, hq0, hq1, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            Polynomial.eval_C] at this
          exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h02.symm))).resolve_left
            (sub_ne_zero.mpr h12.symm)
        obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hr2'
        have hP_eq : P = (Polynomial.X - Polynomial.C α0) * (Polynomial.X - Polynomial.C α1) *
            (Polynomial.X - Polynomial.C α2) * q2 := by rw [hq0, hq1, hq2]; ring
        have h3_mon : ((Polynomial.X - Polynomial.C α0) * (Polynomial.X - Polynomial.C α1) *
            (Polynomial.X - Polynomial.C α2)).Monic :=
          ((Polynomial.monic_X_sub_C α0).mul (Polynomial.monic_X_sub_C α1)).mul (Polynomial.monic_X_sub_C α2)
        have hq2_ne : q2 ≠ 0 := fun h => hP_mon.ne_zero (by rw [hP_eq, h, mul_zero])
        have hq2_mon : q2.Monic := by
          have h1 := congrArg Polynomial.leadingCoeff hP_eq
          rw [hP_mon.leadingCoeff, Polynomial.leadingCoeff_mul, h3_mon.leadingCoeff, one_mul] at h1
          exact h1.symm
        have hq2_deg : q2.natDegree = 0 := by
          have h1 := congrArg Polynomial.natDegree hP_eq
          rw [hP_deg, Polynomial.natDegree_mul h3_mon.ne_zero hq2_ne,
            Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C α0).mul (Polynomial.monic_X_sub_C α1)).ne_zero
              (Polynomial.monic_X_sub_C α2).ne_zero,
            Polynomial.natDegree_mul (Polynomial.monic_X_sub_C α0).ne_zero (Polynomial.monic_X_sub_C α1).ne_zero,
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C] at h1
          omega
        have hq2_one : q2 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq2_mon hq2_deg
        rw [hP_eq, hq2_one, mul_one]
      have hfac : (Stage2.qfPolyY_ratFunc ℚ_[7]).map
            ((laurentComp φ hφ0 hφ_ne).comp (Stage2.ratFuncToLaurent ℚ_[7])) =
          (Polynomial.X - Polynomial.C (laurentComp φ hφ0 hφ_ne (Stage2.infAlpha ℚ_[7] .P0))) *
          (Polynomial.X - Polynomial.C (laurentComp φ hφ0 hφ_ne (Stage2.infAlpha ℚ_[7] .P1))) *
          (Polynomial.X - Polynomial.C (laurentComp φ hφ0 hφ_ne (Stage2.infAlpha ℚ_[7] .P2))) := by
        have h1 := congrArg (Polynomial.map (laurentComp φ hφ0 hφ_ne)) hfac0
        rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
          Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          Polynomial.map_C, Polynomial.map_C] at h1
        exact h1
      rw [hfac, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C] at hroot_poly
      have hα_ne : ∀ q : Stage2.InfPlace, Stage2.infAlpha ℚ_[7] q ≠ 0 := fun q h0 => by
        have ho := congrArg HahnSeries.order h0
        cases q <;> simp [Stage2.infAlpha_order_P0, Stage2.infAlpha_order_P1, Stage2.infAlpha_order_P2] at ho
      have hord_c : ∀ q : Stage2.InfPlace,
          (laurentComp φ hφ0 hφ_ne (Stage2.infAlpha ℚ_[7] q)).order = (Stage2.infAlpha ℚ_[7] q).order :=
        fun q => laurentComp_order_eq φ u hφ0 hu0 hφ_eq _ (hα_ne q)
      have hx1_ord : x1.order = (Stage2.infAlpha ℚ_[7] p).order := by rw [hx1_def]; exact hord_x
      rw [Stage2.infEmb_root]
      rcases mul_eq_zero.mp hroot_poly with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · have heq := sub_eq_zero.mp h0
          cases p with
          | P0 => exact heq
          | P1 => exfalso; have := congrArg HahnSeries.order heq; rw [hx1_ord, hord_c .P0, Stage2.infAlpha_order_P1, Stage2.infAlpha_order_P0] at this; omega
          | P2 => exfalso; have := congrArg HahnSeries.order heq; rw [hx1_ord, hord_c .P0, Stage2.infAlpha_order_P2, Stage2.infAlpha_order_P0] at this; omega
        · have heq := sub_eq_zero.mp h1
          cases p with
          | P0 => exfalso; have := congrArg HahnSeries.order heq; rw [hx1_ord, hord_c .P1, Stage2.infAlpha_order_P0, Stage2.infAlpha_order_P1] at this; omega
          | P1 => exact heq
          | P2 => exfalso; have := congrArg HahnSeries.order heq; rw [hx1_ord, hord_c .P1, Stage2.infAlpha_order_P2, Stage2.infAlpha_order_P1] at this; omega
      · have heq := sub_eq_zero.mp h2
        cases p with
        | P0 => exfalso; have := congrArg HahnSeries.order heq; rw [hx1_ord, hord_c .P2, Stage2.infAlpha_order_P0, Stage2.infAlpha_order_P2] at this; omega
        | P1 => exfalso; have := congrArg HahnSeries.order heq; rw [hx1_ord, hord_c .P2, Stage2.infAlpha_order_P1, Stage2.infAlpha_order_P2] at this; omega
        | P2 => exact heq
    exact AdjoinRoot.ringHom_ext (RingHom.ext hrf_eq) hroot_eq
  -- Step 3: Apply `laurent_res_comp` (`e = 1`)!
  have hQX_ne : ptLaurentEmb Q 0 (Stage2.Q_X_func ℚ_[7]) ≠ 0 := by
    rw [hemb_eq, RingHom.comp_apply]
    intro h0
    have h1 := (laurentComp φ hφ0 hφ_ne).injective (h0.trans (map_zero _).symm)
    have h2 := (Stage2.infEmb ℚ_[7] p).injective (h1.trans (map_zero _).symm)
    exact Stage2.Q_X_func_ne_zero ℚ_[7] h2
  have hom2_eq : ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (S.omegaPullPS 2)) =
      ((ofPSQ φ)⁻¹ ^ 2 * ofPSQ (psDeriv φ)) / ptLaurentEmb Q 0 (Stage2.Q_X_func ℚ_[7]) := by
    have hm := ptLaurentEmb_omegaPull2_mul_Q_X Q 0
    rw [shiftPS_zero, hy_eq_inv, laurentDeriv_inv hφL_ne, laurentDeriv_ofPS, neg_div, neg_neg] at hm
    apply eq_div_of_mul_eq hQX_ne
    rw [hm, div_eq_mul_inv, inv_pow, mul_comm]
  rw [hom2_eq]
  have hrew : ptLaurentEmb Q 0 H * (((ofPSQ φ)⁻¹ ^ 2 * ofPSQ (psDeriv φ)) / ptLaurentEmb Q 0 (Stage2.Q_X_func ℚ_[7])) =
      laurentComp φ hφ0 hφ_ne (Stage2.infEmb ℚ_[7] p (H / Stage2.Q_X_func ℚ_[7]) * HahnSeries.single (-2 : ℤ) 1) *
        ofPSQ (psDeriv φ) := by
    rw [map_mul, show HahnSeries.single (-2 : ℤ) (1 : ℚ_[7]) = (HahnSeries.single (-1 : ℤ) 1) ^ 2 by
        rw [HahnSeries.single_pow]; simp,
      map_pow, laurentComp_single_neg_one, ← RingHom.comp_apply, ← hemb_eq, map_div₀]
    dsimp only [ofPSQ] at hφL_ne ⊢
    field_simp [hQX_ne, hφL_ne]
  rw [hrew, laurent_res_comp φ hφ0 1 le_rfl u hu0 (by simpa using hφ_eq)]
  rw [Nat.cast_one, one_mul, mul_comm, HahnSeries.coeff_single_mul, one_mul]
  rfl

/-! ## Section 4: `Field AInfQ7`, Full Infinity Power Series `uInfPS`, and `infL1Emb` -/

/-- Every nonzero element of `AInfQ7` is invertible (via scaling into `AInfZ7` and `isUnit_in_AInfZ7_of_mod7`). -/
theorem isUnit_AInfQ7_of_ne_zero (x : AInfQ7) (hx : x ≠ 0) : IsUnit x := by
  let S : Finset ℚ_[7] := ({x.c0, x.c1, x.c2, x.c3} : Finset ℚ_[7]).filter (· ≠ 0)
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ c ∈ ({x.c0, x.c1, x.c2, x.c3} : Finset ℚ_[7]), c = 0 := fun c hc => by
      by_contra hne
      have : c ∈ S := Finset.mem_filter.mpr ⟨hc, hne⟩
      rw [hemp] at this; exact Finset.notMem_empty c this
    apply hx; apply AInfQ7.ext
    · exact hzero _ (by simp)
    · exact hzero _ (by simp)
    · exact hzero _ (by simp)
    · exact hzero _ (by simp)
  -- Pick `c_max ∈ S` attaining the maximum norm among `{x.c0, x.c1, x.c2, x.c3}`!
  obtain ⟨cmax, hcmax_mem, hcmax_ge⟩ := S.exists_max_image (fun c : ℚ_[7] => ‖c‖) hS_ne
  have hcmax_ne : cmax ≠ 0 := (Finset.mem_filter.mp hcmax_mem).2
  have hscale_le : ∀ c ∈ ({x.c0, x.c1, x.c2, x.c3} : Finset ℚ_[7]), ‖cmax⁻¹ * c‖ ≤ 1 := fun c hc => by
    by_cases hc0 : c = 0
    · rw [hc0, mul_zero, norm_zero]; norm_num
    · rw [norm_mul, norm_inv]
      have hle : ‖c‖ ≤ ‖cmax‖ := hcmax_ge c (Finset.mem_filter.mpr ⟨hc, hc0⟩)
      have hpos : 0 < ‖cmax‖ := norm_pos_iff.mpr hcmax_ne
      exact (inv_mul_le_iff₀ hpos).mpr (by rwa [mul_one])
  let aZ : AInfZ7 :=
    ⟨⟨cmax⁻¹ * x.c0, hscale_le _ (by simp)⟩,
     ⟨cmax⁻¹ * x.c1, hscale_le _ (by simp)⟩,
     ⟨cmax⁻¹ * x.c2, hscale_le _ (by simp)⟩,
     ⟨cmax⁻¹ * x.c3, hscale_le _ (by simp)⟩⟩
  have haZ_mod7 : toAInfF7 aZ ≠ ⟨0, 0, 0, 0⟩ := by
    have hmem4 := (Finset.mem_filter.mp hcmax_mem).1
    have hone : PadicInt.toZMod (1 : ℤ_[7]) = 1 := map_one _
    have hc1 : cmax⁻¹ * cmax = 1 := inv_mul_cancel₀ hcmax_ne
    intro h0
    have h0' := congrArg AInfF7.c0 h0
    have h1' := congrArg AInfF7.c1 h0
    have h2' := congrArg AInfF7.c2 h0
    have h3' := congrArg AInfF7.c3 h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem4
    rcases hmem4 with rfl | rfl | rfl | rfl
    · have : aZ.c0 = 1 := PadicInt.coe_inj.mp hc1
      rw [toAInfF7, this, hone] at h0'; exact one_ne_zero h0'
    · have : aZ.c1 = 1 := PadicInt.coe_inj.mp hc1
      rw [toAInfF7, this, hone] at h1'; exact one_ne_zero h1'
    · have : aZ.c2 = 1 := PadicInt.coe_inj.mp hc1
      rw [toAInfF7, this, hone] at h2'; exact one_ne_zero h2'
    · have : aZ.c3 = 1 := PadicInt.coe_inj.mp hc1
      rw [toAInfF7, this, hone] at h3'; exact one_ne_zero h3'
  have huZ := isUnit_in_AInfZ7_of_mod7 aZ haZ_mod7
  rcases huZ with ⟨u, hu⟩
  refine isUnit_iff_exists_inv.mpr ⟨AInfQ7.scale cmax⁻¹ u⁻¹.1.coeQ7, ?_⟩
  have haZ_eq : aZ.coeQ7 = AInfQ7.scale cmax⁻¹ x := by
    apply AInfQ7.ext <;> rfl
  have hmul_scale : ∀ (q : ℚ_[7]) (a b : AInfQ7), AInfQ7.scale q a * b = AInfQ7.scale q (a * b) := fun q a b => by
    apply AInfQ7.ext <;> simp [AInfQ7.scale, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;> ring
  have hmul_scale_r : ∀ (q : ℚ_[7]) (a b : AInfQ7), a * AInfQ7.scale q b = AInfQ7.scale q (a * b) := fun q a b => by
    rw [mul_comm, hmul_scale, mul_comm]
  have hu1 : aZ.coeQ7 * u⁻¹.1.coeQ7 = 1 := by
    rw [← AInfZ7.coeQ7_mul, ← hu, u.mul_inv, AInfZ7.coeQ7_one]
  rw [hmul_scale_r, ← hmul_scale, ← haZ_eq, hu1]

noncomputable instance : Field AInfQ7 := by
  let invFun : AInfQ7 → AInfQ7 := fun x =>
    if h : x = 0 then 0 else (isUnit_AInfQ7_of_ne_zero x h).unit⁻¹.1
  have hmul_inv : ∀ a : AInfQ7, a ≠ 0 → a * invFun a = 1 := fun a ha => by
    simp only [invFun, ha, ↓reduceDIte]
    exact (isUnit_AInfQ7_of_ne_zero a ha).mul_val_inv
  have hinv_zero : invFun 0 = 0 := by simp [invFun]
  have h01 : (0 : AInfQ7) ≠ 1 := fun h0 => zero_ne_one (congrArg AInfQ7.c0 h0)
  letI : Inv AInfQ7 := ⟨invFun⟩
  letI : Nontrivial AInfQ7 := ⟨⟨0, 1, h01⟩⟩
  exact
    { inv := invFun
      exists_pair_ne := ⟨0, 1, h01⟩
      mul_inv_cancel := hmul_inv
      inv_zero := hinv_zero
      nnqsmul := _
      qsmul := _ }

/-- Canonical ring homomorphism `ℚ_[7] →+* AInfQ7`. -/
noncomputable def ofQ7AInfHom : ℚ_[7] →+* AInfQ7 where
  toFun := AInfQ7.ofQ7
  map_one' := rfl
  map_mul' _ _ := by
    apply AInfQ7.ext <;>
      simp [AInfQ7.ofQ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
  map_zero' := rfl
  map_add' _ _ := by apply AInfQ7.ext <;> simp [AInfQ7.ofQ7]

instance : CharZero AInfQ7 := ⟨fun _ _ h => Nat.cast_injective (R := ℚ_[7]) (congrArg AInfQ7.c0 h)⟩

/-- Truncation ring homomorphism `PowerSeries AInfQ7 →+* Ser5Q7` mod `s^5`. -/
noncomputable def toSer5Q7 : PowerSeries AInfQ7 →+* Ser5Q7 where
  toFun f := ⟨PowerSeries.coeff 0 f, PowerSeries.coeff 1 f, PowerSeries.coeff 2 f,
    PowerSeries.coeff 3 f, PowerSeries.coeff 4 f⟩
  map_one' := by apply Ser5Q7.ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    apply Ser5Q7.ext <;>
      simp only [ps_coeff_mul_eq_sum,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Ser5Q7.mul_s0, Ser5Q7.mul_s1,
        Ser5Q7.mul_s2, Ser5Q7.mul_s3, Ser5Q7.mul_s4]
  map_zero' := by apply Ser5Q7.ext <;> simp
  map_add' f g := by apply Ser5Q7.ext <;> simp

/-- Recursive full power series `uInfPS(s) = ∑ u_n s^n ∈ PowerSeries AInfQ7` solving
`qfPoly uInfPS 1 (X - 1 - uInfPS) = 0` at `L1 = 0`. -/
noncomputable def uInfCoeff : ℕ → AInfQ7 :=
  WellFounded.fix Nat.lt_wfRel.wf fun n ih =>
    match n with
    | 0 => AInfQ7.alpha
    | k + 1 =>
      -(ofAInfQ7 invDQSer.s0) * PowerSeries.coeff (k + 1)
        (let uT := PowerSeries.mk (fun j => if hj : j < k + 1 then ih j hj else 0)
         qfPoly uT 1 (PowerSeries.X - 1 - uT))

theorem uInfCoeff_zero : uInfCoeff 0 = AInfQ7.alpha := by
  unfold uInfCoeff; rw [WellFounded.fix_eq]

theorem uInfCoeff_succ (k : ℕ) :
    uInfCoeff (k + 1) = -(ofAInfQ7 invDQSer.s0) * PowerSeries.coeff (k + 1)
      (let uT := PowerSeries.mk (fun j => if j < k + 1 then uInfCoeff j else 0)
       qfPoly uT 1 (PowerSeries.X - 1 - uT)) := by
  unfold uInfCoeff; rw [WellFounded.fix_eq]; rfl

noncomputable def uInfPS : PowerSeries AInfQ7 := PowerSeries.mk uInfCoeff
noncomputable def xInfPS : PowerSeries AInfQ7 := uInfPS
noncomputable def yInfPS : PowerSeries AInfQ7 := 1
noncomputable def zInfPS : PowerSeries AInfQ7 := PowerSeries.X - 1 - uInfPS

theorem coeff_uInfPS_zero : PowerSeries.coeff 0 uInfPS = AInfQ7.alpha := by
  simp [uInfPS, uInfCoeff_zero]

private lemma ofAInfQ7_xSer_s0 : ofAInfQ7 xSer.s0 = AInfQ7.alpha := by
  apply AInfQ7.ext <;> simp [xSer, uSer, ofAInfQ7, AInfQ7.alpha]

private lemma ofAInfQ7_ySer_s0 : ofAInfQ7 ySer.s0 = 1 := by
  apply AInfQ7.ext <;> simp [ySer, ofAInfQ7]

private lemma ofAInfQ7_zSer_s0 : ofAInfQ7 zSer.s0 = -1 - AInfQ7.alpha := by
  have h0 := congrArg (fun f : Ser5 => ofAInfQ7 f.s0) xSer_add_ySer_add_zSer
  change ofAInfQ7 (xSer.s0 + ySer.s0 + zSer.s0) = ofAInfQ7 Ser5.varS.s0 at h0
  rw [map_add, map_add, ofAInfQ7_xSer_s0, ofAInfQ7_ySer_s0] at h0
  have hv : ofAInfQ7 Ser5.varS.s0 = 0 := by apply AInfQ7.ext <;> simp [Ser5.varS, ofAInfQ7]
  rw [hv] at h0
  linear_combination h0

private lemma dQ0_mul_invDQ0_inf :
    (qfDx AInfQ7.alpha 1 (-1 - AInfQ7.alpha) - qfDz AInfQ7.alpha 1 (-1 - AInfQ7.alpha)) *
      ofAInfQ7 invDQSer.s0 = 1 := by
  let hs0_hom : Ser5 →+* AInfQ7 :=
    { toFun := fun f => ofAInfQ7 f.s0
      map_one' := by simp
      map_mul' := fun a b => by change ofAInfQ7 (a.s0 * b.s0) = _; exact map_mul ofAInfQ7 a.s0 b.s0
      map_zero' := by simp
      map_add' := fun a b => by change ofAInfQ7 (a.s0 + b.s0) = _; exact map_add ofAInfQ7 a.s0 b.s0 }
  have h1 := congrArg hs0_hom dQ_mul_invDQ
  rw [map_mul, map_sub, Stage2.map_qfDx, Stage2.map_qfDz, map_one] at h1
  change (qfDx (ofAInfQ7 xSer.s0) (ofAInfQ7 ySer.s0) (ofAInfQ7 zSer.s0) -
    qfDz (ofAInfQ7 xSer.s0) (ofAInfQ7 ySer.s0) (ofAInfQ7 zSer.s0)) * ofAInfQ7 invDQSer.s0 = 1 at h1
  rwa [ofAInfQ7_xSer_s0, ofAInfQ7_ySer_s0, ofAInfQ7_zSer_s0] at h1

private lemma qfPoly_uInf0 : qfPoly AInfQ7.alpha 1 (-1 - AInfQ7.alpha) = 0 := by
  let hs0_hom : Ser5 →+* AInfQ7 :=
    { toFun := fun f => ofAInfQ7 f.s0
      map_one' := by simp
      map_mul' := fun a b => by change ofAInfQ7 (a.s0 * b.s0) = _; exact map_mul ofAInfQ7 a.s0 b.s0
      map_zero' := by simp
      map_add' := fun a b => by change ofAInfQ7 (a.s0 + b.s0) = _; exact map_add ofAInfQ7 a.s0 b.s0 }
  have h1 := congrArg hs0_hom qfPoly_at_inf
  rw [Stage2.map_qfPoly, map_zero] at h1
  change qfPoly (ofAInfQ7 xSer.s0) (ofAInfQ7 ySer.s0) (ofAInfQ7 zSer.s0) = 0 at h1
  rwa [ofAInfQ7_xSer_s0, ofAInfQ7_ySer_s0, ofAInfQ7_zSer_s0] at h1

/-- Polynomial perturbation lemma for `qfPoly (u + d) 1 (X - 1 - (u + d))` at degree `k + 1`
whenever `d` vanishes up to degree `k` (`∀ j ≤ k, coeff j d = 0`). -/
private lemma coeff_qfPoly_inf_perturb (k : ℕ) (u d : PowerSeries AInfQ7)
    (hu0 : PowerSeries.coeff 0 u = AInfQ7.alpha)
    (hd : ∀ j ≤ k, PowerSeries.coeff j d = 0) :
    PowerSeries.coeff (k + 1) (qfPoly (u + d) 1 (PowerSeries.X - 1 - (u + d))) =
      PowerSeries.coeff (k + 1) (qfPoly u 1 (PowerSeries.X - 1 - u)) +
      (qfDx AInfQ7.alpha 1 (-1 - AInfQ7.alpha) - qfDz AInfQ7.alpha 1 (-1 - AInfQ7.alpha)) *
        PowerSeries.coeff (k + 1) d := by
  let z : PowerSeries AInfQ7 := PowerSeries.X - 1 - u
  have hz_sub : PowerSeries.X - 1 - (u + d) = z - d := by dsimp only [z]; ring
  rw [hz_sub]
  have hdiff : qfPoly (u + d) 1 (z - d) = qfPoly u 1 z + (qfDx u 1 z - qfDz u 1 z) * d +
      d ^ 2 * (-4 * d ^ 2 + d * (-10 * u + 6 * z + 5) - 6 * u ^ 2 + 18 * u * z + 2 * u - 13 * z) := by
    unfold qfPoly qfDx qfDz; ring
  rw [hdiff, map_add, map_add]
  have hd2_zero : ∀ j ≤ k + 1, PowerSeries.coeff j (d ^ 2) = 0 := fun j hj => by
    rw [sq, ps_coeff_mul_eq_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i ≤ k
    · rw [hd i h1, zero_mul]
    · rw [hd (j - i) (by omega), mul_zero]
  have hrem0 : PowerSeries.coeff (k + 1)
      (d ^ 2 * (-4 * d ^ 2 + d * (-10 * u + 6 * z + 5) - 6 * u ^ 2 + 18 * u * z + 2 * u - 13 * z)) = 0 := by
    rw [ps_coeff_mul_eq_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hd2_zero i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), zero_mul]
  rw [hrem0, add_zero]
  congr 1
  rw [ps_coeff_mul_eq_sum, Finset.sum_eq_single 0]
  · rw [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_sub, Stage2.map_qfDx, Stage2.map_qfDz,
      map_one]
    have hu0' : PowerSeries.constantCoeff u = AInfQ7.alpha := by rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
    have hz0 : PowerSeries.constantCoeff z = -1 - AInfQ7.alpha := by
      simp [z, hu0']
    rw [hu0', hz0]
  · intro i hi hi0
    have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hd (k + 1 - i) (by omega), mul_zero]
  · simp

theorem qfPoly_uInfPS : qfPoly xInfPS yInfPS zInfPS = 0 := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
    have hc0 : PowerSeries.coeff 0 (qfPoly xInfPS yInfPS zInfPS) =
        qfPoly (PowerSeries.coeff 0 xInfPS) (PowerSeries.coeff 0 yInfPS) (PowerSeries.coeff 0 zInfPS) := by
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, Stage2.map_qfPoly]
    rw [hc0]
    have hx0 : PowerSeries.coeff 0 xInfPS = AInfQ7.alpha := coeff_uInfPS_zero
    have hy0 : PowerSeries.coeff 0 yInfPS = 1 := by simp [yInfPS]
    have hz0 : PowerSeries.coeff 0 zInfPS = -1 - AInfQ7.alpha := by
      simp only [zInfPS, map_sub, PowerSeries.coeff_zero_X, PowerSeries.coeff_zero_eq_constantCoeff, map_one]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_uInfPS_zero]; ring
    rw [hx0, hy0, hz0, qfPoly_uInf0]; rfl
  | succ k =>
    let uT : PowerSeries AInfQ7 := PowerSeries.mk fun j => if j < k + 1 then uInfCoeff j else 0
    let d : PowerSeries AInfQ7 := uInfPS - uT
    have huT0 : PowerSeries.coeff 0 uT = AInfQ7.alpha := by simp [uT, uInfCoeff_zero]
    have hd_lt : ∀ j ≤ k, PowerSeries.coeff j d = 0 := fun j hj => by
      simp [d, uInfPS, uT, hj]
    have hd_k1 : PowerSeries.coeff (k + 1) d = uInfCoeff (k + 1) := by
      simp [d, uInfPS, uT]
    have hu_eq : uInfPS = uT + d := by simp [d]
    change PowerSeries.coeff (k + 1) (qfPoly uInfPS 1 (PowerSeries.X - 1 - uInfPS)) = 0
    rw [hu_eq, coeff_qfPoly_inf_perturb k uT d huT0 hd_lt, hd_k1, uInfCoeff_succ k]
    have hmul : (qfDx AInfQ7.alpha 1 (-1 - AInfQ7.alpha) - qfDz AInfQ7.alpha 1 (-1 - AInfQ7.alpha)) *
        (-(ofAInfQ7 invDQSer.s0) * PowerSeries.coeff (k + 1) (qfPoly uT 1 (PowerSeries.X - 1 - uT))) =
        -PowerSeries.coeff (k + 1) (qfPoly uT 1 (PowerSeries.X - 1 - uT)) := by
      rw [neg_mul, mul_neg, ← mul_assoc, dQ0_mul_invDQ0_inf, one_mul]
    rw [hmul, add_neg_cancel]

/-- Truncation of `uInfPS` mod `s^5` equals `ofSer5Q7 uSer`! -/
theorem toSer5Q7_uInfPS : toSer5Q7 uInfPS = ofSer5Q7 uSer := by
  -- Lift `ofSer5Q7 uSer` to a degree-4 polynomial in `PowerSeries AInfQ7` and use uniqueness mod `X^5`!
  let v : PowerSeries AInfQ7 :=
    PowerSeries.C (ofAInfQ7 uSer.s0) + PowerSeries.C (ofAInfQ7 uSer.s1) * PowerSeries.X +
    PowerSeries.C (ofAInfQ7 uSer.s2) * PowerSeries.X ^ 2 +
    PowerSeries.C (ofAInfQ7 uSer.s3) * PowerSeries.X ^ 3 +
    PowerSeries.C (ofAInfQ7 uSer.s4) * PowerSeries.X ^ 4
  have hv_ser5 : toSer5Q7 v = ofSer5Q7 uSer := by
    apply Ser5Q7.ext <;>
      simp [toSer5Q7, v, ofSer5Q7, PowerSeries.coeff_C]
  have hv_q0 : toSer5Q7 (qfPoly v 1 (PowerSeries.X - 1 - v)) = 0 := by
    rw [Stage2.map_qfPoly, map_one, map_sub, map_sub, map_one, hv_ser5]
    have hvar : toSer5Q7 (PowerSeries.X : PowerSeries AInfQ7) = ofSer5Q7 Ser5.varS := by
      apply Ser5Q7.ext <;> simp [toSer5Q7, ofSer5Q7, Ser5.varS, PowerSeries.coeff_X]
    rw [hvar]
    have h1 := congrArg ofSer5Q7 qfPoly_at_inf
    rw [Stage2.map_qfPoly, map_zero] at h1
    simpa [xSer, ySer, zSer, map_sub, map_one] using h1
  have hv0 : PowerSeries.coeff 0 v = AInfQ7.alpha := by
    have h0 := congrArg Ser5Q7.s0 hv_ser5
    change PowerSeries.coeff 0 v = ofAInfQ7 uSer.s0 at h0
    rw [h0]; apply AInfQ7.ext <;> simp [uSer, ofAInfQ7, AInfQ7.alpha]
  have hcoeff_eq : ∀ n < 5, PowerSeries.coeff n uInfPS = PowerSeries.coeff n v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      cases n with
      | zero => rw [coeff_uInfPS_zero, hv0]
      | succ k =>
        let d : PowerSeries AInfQ7 := uInfPS - v
        have hd : ∀ j ≤ k, PowerSeries.coeff j d = 0 := fun j hj => by
          simp [d, ih j (by omega) (by omega)]
        have hpert := coeff_qfPoly_inf_perturb k v d hv0 hd
        have huv : v + d = uInfPS := by simp [d]
        rw [huv] at hpert
        have hL0 : PowerSeries.coeff (k + 1) (qfPoly uInfPS 1 (PowerSeries.X - 1 - uInfPS)) = 0 := by
          change PowerSeries.coeff (k + 1) (qfPoly xInfPS yInfPS zInfPS) = 0
          rw [qfPoly_uInfPS, map_zero]
        have hR0 : PowerSeries.coeff (k + 1) (qfPoly v 1 (PowerSeries.X - 1 - v)) = 0 := by
          have h0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases h0 with rfl | rfl | rfl | rfl
          · exact congrArg Ser5Q7.s1 hv_q0
          · exact congrArg Ser5Q7.s2 hv_q0
          · exact congrArg Ser5Q7.s3 hv_q0
          · exact congrArg Ser5Q7.s4 hv_q0
        rw [hL0, hR0, zero_add] at hpert
        have hd0 : PowerSeries.coeff (k + 1) d = 0 := by
          have hm := congrArg (ofAInfQ7 invDQSer.s0 * ·) hpert
          rw [mul_zero, ← mul_assoc, mul_comm (ofAInfQ7 invDQSer.s0), dQ0_mul_invDQ0_inf, one_mul] at hm
          exact hm.symm
        simpa [d, sub_eq_zero] using hd0
  rw [← hv_ser5]
  apply Ser5Q7.ext
  · exact hcoeff_eq 0 (by omega)
  · exact hcoeff_eq 1 (by omega)
  · exact hcoeff_eq 2 (by omega)
  · exact hcoeff_eq 3 (by omega)
  · exact hcoeff_eq 4 (by omega)

theorem toSer5Q7_xInfPS : toSer5Q7 xInfPS = ofSer5Q7 xSer := toSer5Q7_uInfPS
theorem toSer5Q7_yInfPS : toSer5Q7 yInfPS = ofSer5Q7 ySer := by
  apply Ser5Q7.ext <;> simp [toSer5Q7, yInfPS, ySer, ofSer5Q7, PowerSeries.coeff_one]
theorem toSer5Q7_zInfPS : toSer5Q7 zInfPS = ofSer5Q7 zSer := by
  have hvar : toSer5Q7 (PowerSeries.X : PowerSeries AInfQ7) = ofSer5Q7 Ser5.varS := by
    apply Ser5Q7.ext <;> simp [toSer5Q7, ofSer5Q7, Ser5.varS, PowerSeries.coeff_X]
  simp only [zInfPS, map_sub, map_one, hvar, toSer5Q7_uInfPS, zSer, map_sub, map_one]

/-- Invertibility of `zInfPS` and `(qfDx - qfDz)(xInfPS, yInfPS, zInfPS)` in `PowerSeries AInfQ7`. -/
theorem isUnit_zInfPS : IsUnit zInfPS := by
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  have hz0 : PowerSeries.constantCoeff zInfPS = -1 - AInfQ7.alpha := by
    simp [zInfPS, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_uInfPS_zero]
  rw [hz0]
  intro h0
  have := congrArg AInfQ7.c0 h0
  simp [AInfQ7.alpha] at this

theorem isUnit_dQInfPS : IsUnit (qfDx xInfPS yInfPS zInfPS - qfDz xInfPS yInfPS zInfPS) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  have hc0 : PowerSeries.constantCoeff (qfDx xInfPS yInfPS zInfPS - qfDz xInfPS yInfPS zInfPS) =
      qfDx AInfQ7.alpha 1 (-1 - AInfQ7.alpha) - qfDz AInfQ7.alpha 1 (-1 - AInfQ7.alpha) := by
    have hx0 : PowerSeries.constantCoeff xInfPS = AInfQ7.alpha := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact coeff_uInfPS_zero
    have hy0 : PowerSeries.constantCoeff yInfPS = 1 := by simp [yInfPS]
    have hz0 : PowerSeries.constantCoeff zInfPS = -1 - AInfQ7.alpha := by
      simp [zInfPS, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_uInfPS_zero]
    rw [map_sub, Stage2.map_qfDx, Stage2.map_qfDz, hx0, hy0, hz0]
  rw [hc0]
  intro h0
  have h1 := dQ0_mul_invDQ0_inf
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

noncomputable def invDQInfPS : PowerSeries AInfQ7 := (isUnit_dQInfPS).unit⁻¹.1

theorem invDQInfPS_mul :
    invDQInfPS * (qfDx xInfPS yInfPS zInfPS - qfDz xInfPS yInfPS zInfPS) = 1 :=
  (isUnit_dQInfPS).val_inv_mul

theorem toSer5Q7_invDQInfPS : toSer5Q7 invDQInfPS = ofSer5Q7 invDQSer := by
  have h1 := congrArg toSer5Q7 invDQInfPS_mul
  rw [map_mul, map_sub, Stage2.map_qfDx, Stage2.map_qfDz, map_one,
    toSer5Q7_xInfPS, toSer5Q7_yInfPS, toSer5Q7_zInfPS] at h1
  have h2 := congrArg ofSer5Q7 dQ_mul_invDQ
  rw [map_mul, map_sub, Stage2.map_qfDx, Stage2.map_qfDz, map_one] at h2
  calc toSer5Q7 invDQInfPS
      = toSer5Q7 invDQInfPS * ((qfDx (ofSer5Q7 xSer) (ofSer5Q7 ySer) (ofSer5Q7 zSer) -
          qfDz (ofSer5Q7 xSer) (ofSer5Q7 ySer) (ofSer5Q7 zSer)) * ofSer5Q7 invDQSer) := by rw [h2, mul_one]
    _ = (toSer5Q7 invDQInfPS * (qfDx (ofSer5Q7 xSer) (ofSer5Q7 ySer) (ofSer5Q7 zSer) -
          qfDz (ofSer5Q7 xSer) (ofSer5Q7 ySer) (ofSer5Q7 zSer))) * ofSer5Q7 invDQSer := (mul_assoc _ _ _).symm
    _ = ofSer5Q7 invDQSer := by rw [h1, one_mul]

/-- Full 2nd-kind differential numerator `etaInfPS j` in `PowerSeries AInfQ7` (`η_j = etaInfPS j * s^{-3} ds`). -/
noncomputable def etaInfPS (j : Fin 3) : PowerSeries AInfQ7 :=
  PowerSeries.C (AInfQ7.ofQ7 ((etaDen : ℚ_[7])⁻¹)) * pEtaNum j xInfPS yInfPS zInfPS * invDQInfPS

theorem toSer5Q7_etaInfPS (j : Fin 3) : toSer5Q7 (etaInfPS j) = ofSer5Q7 (etaSer j) := by
  unfold etaInfPS etaSer pEtaSer
  rw [map_mul, map_mul, map_pEtaNum, toSer5Q7_xInfPS, toSer5Q7_yInfPS, toSer5Q7_zInfPS,
    toSer5Q7_invDQInfPS, map_mul, map_mul, map_pEtaNum]
  congr 2
  apply Ser5Q7.ext
  · simp only [toSer5Q7, ofSer5Q7, Ser5.ofRat, Ser5.ofAInf, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, PowerSeries.coeff_C, ↓reduceIte]
    apply AInfQ7.ext <;> simp [AInfQ7.ofQ7, ofAInfQ7, AInf.ofRat]
  · simp [toSer5Q7, ofSer5Q7, Ser5.ofRat, Ser5.ofAInf]
  · simp [toSer5Q7, ofSer5Q7, Ser5.ofRat, Ser5.ofAInf]
  · simp [toSer5Q7, ofSer5Q7, Ser5.ofRat, Ser5.ofAInf]
  · simp [toSer5Q7, ofSer5Q7, Ser5.ofRat, Ser5.ofAInf]

/-- Evaluation of `g ∈ V d ℤ_[7]` at `L1 = 0` in `PowerSeries AInfQ7`. -/
noncomputable def evalV_InfPS (d : ℕ) (g : Stage2.V d ℤ_[7]) : PowerSeries AInfQ7 :=
  Stage2.evalV d (Stage2.mapV d (PowerSeries.C.comp (ofQ7AInfHom.comp (algebraMap ℤ_[7] ℚ_[7]))) g)
    xInfPS yInfPS zInfPS

theorem toSer5Q7_evalV_InfPS (d : ℕ) (g : Stage2.V d ℤ_[7]) :
    toSer5Q7 (evalV_InfPS d g) = (evalV_Ser5Z7 d g).coeQ7 := by
  let coe5 : Ser5Z7 →+* Ser5Q7 :=
    { toFun := Ser5Z7.coeQ7
      map_one' := by apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_one, AInfZ7.coeQ7_zero]
      map_mul' := fun a b => by
        apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_mul, AInfZ7.coeQ7_add]
      map_zero' := by apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_zero]
      map_add' := fun a b => by apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_add] }
  change toSer5Q7 (evalV_InfPS d g) = coe5 (evalV_Ser5Z7 d g)
  rw [evalV_InfPS, evalV_Ser5Z7, Stage2.mapV_evalV, Stage2.mapV_evalV,
    toSer5Q7_xInfPS, toSer5Q7_yInfPS, toSer5Q7_zInfPS]
  have hx : coe5 xSerZ7 = ofSer5Q7 xSer := by
    apply Ser5Q7.ext <;> apply AInfQ7.ext <;> simp [coe5, xSerZ7, ofSer5Z7, ofSer5Q7, Ser5Z7.coeQ7,
      ofAInfZ7, AInfZ7.coeQ7, ofAInfQ7, ratToZ7]
  have hy : coe5 ySerZ7 = ofSer5Q7 ySer := by
    apply Ser5Q7.ext <;> apply AInfQ7.ext <;> simp [coe5, ySerZ7, ofSer5Z7, ofSer5Q7, Ser5Z7.coeQ7,
      ofAInfZ7, AInfZ7.coeQ7, ofAInfQ7, ratToZ7]
  have hz : coe5 zSerZ7 = ofSer5Q7 zSer := by
    apply Ser5Q7.ext <;> apply AInfQ7.ext <;> simp [coe5, zSerZ7, ofSer5Z7, ofSer5Q7, Ser5Z7.coeQ7,
      ofAInfZ7, AInfZ7.coeQ7, ofAInfQ7, ratToZ7]
  rw [hx, hy, hz]
  congr 1; funext t
  change toSer5Q7 (PowerSeries.C (AInfQ7.ofQ7 (g t : ℚ_[7]))) = (Ser5Z7.ofZ7 (g t)).coeQ7
  apply Ser5Q7.ext <;> apply AInfQ7.ext <;>
    simp [toSer5Q7, Ser5Z7.ofZ7, Ser5Z7.ofAInf, Ser5Z7.coeQ7,
      AInfZ7.ofZ7, AInfZ7.coeQ7, AInfQ7.ofQ7]

/-- Laurent series embedding `infL1Emb : Stage2.QfFuncField ℚ_[7] →+* LaurentSeries AInfQ7`
centered at the infinity divisor `L1 = 0` (`s = (X + Y + Z) / Y`). -/
noncomputable def infL1Emb : Stage2.QfFuncField ℚ_[7] →+* LaurentSeries AInfQ7 := by
  let ofPSA := HahnSeries.ofPowerSeries ℤ AInfQ7
  let xL : LaurentSeries AInfQ7 := ofPSA xInfPS / ofPSA zInfPS
  let yL : LaurentSeries AInfQ7 := ofPSA yInfPS / ofPSA zInfPS
  have hz_ne : ofPSA zInfPS ≠ 0 := by
    intro h0
    have h1 : zInfPS = 0 := ofPS_injective (h0.trans (map_zero _).symm)
    exact not_isUnit_zero (h1 ▸ isUnit_zInfPS)
  have hy_not_const : ∀ c : AInfQ7, yL ≠ HahnSeries.C c := by
    intro c hc
    have h1 : ofPSA yInfPS = HahnSeries.C c * ofPSA zInfPS := (div_eq_iff hz_ne).mp hc
    rw [← ofPS_C, ← map_mul] at h1
    have hps : yInfPS = PowerSeries.C c * zInfPS := ofPS_injective h1
    have hc1 := congrArg (PowerSeries.coeff 1) hps
    have hz1 : PowerSeries.coeff 1 zInfPS ≠ 0 := by
      have h1s := congrArg Ser5Q7.s1 toSer5Q7_zInfPS
      change PowerSeries.coeff 1 zInfPS = ofAInfQ7 zSer.s1 at h1s
      rw [h1s]; intro h0
      have hc0 := congrArg AInfQ7.c0 h0
      simp only [ofAInfQ7, zSer, uSer, Ser5.varS, AInfQ7.zero_c0] at hc0
      norm_num [AInf.ofRat] at hc0
    have hc0 := congrArg (PowerSeries.coeff 0) hps
    have hcy : PowerSeries.coeff 0 yInfPS = 1 := by simp [yInfPS]
    have hc_ne : c ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul, map_zero] at hc0; exact one_ne_zero (hcy.symm.trans hc0)
    rw [PowerSeries.coeff_C_mul] at hc1
    have hy1 : PowerSeries.coeff 1 yInfPS = 0 := by simp [yInfPS]
    rw [hy1] at hc1
    exact (mul_ne_zero hc_ne hz1) hc1.symm
  let polyEmb : Polynomial ℚ_[7] →+* LaurentSeries AInfQ7 :=
    Polynomial.eval₂RingHom ((HahnSeries.C (Γ := ℤ)).comp ofQ7AInfHom) yL
  have hpoly_inj : Function.Injective polyEmb := by
    rw [injective_iff_map_eq_zero]
    intro p hp; by_contra hne
    have hmap : p.map ofQ7AInfHom ≠ 0 := by
      intro h0; apply hne; ext k
      have hk := congrArg (fun q : Polynomial AInfQ7 => q.coeff k) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      exact congrArg AInfQ7.c0 hk
    have hpe : Polynomial.eval₂ (HahnSeries.C (Γ := ℤ)) yL (p.map ofQ7AInfHom) = 0 := by
      rw [Polynomial.eval₂_map]; exact hp
    exact laurent_trans_of_not_const yL hy_not_const (p.map ofQ7AInfHom) hmap hpe
  let rfEmb : RatFunc ℚ_[7] →+* LaurentSeries AInfQ7 := IsFractionRing.lift hpoly_inj
  refine AdjoinRoot.lift rfEmb xL ?_
  have hrf : ∀ p : Polynomial ℚ_[7],
      rfEmb (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) p) = polyEmb p :=
    IsFractionRing.lift_algebraMap hpoly_inj
  have hC : ∀ c : ℚ_[7], polyEmb (Polynomial.C c) = HahnSeries.C (AInfQ7.ofQ7 c) :=
    fun c => Polynomial.eval₂_C _ _
  have hX : polyEmb Polynomial.X = yL := Polynomial.eval₂_X _ _
  unfold Stage2.qfPolyY_ratFunc Stage2.qfPolyY
  simp only [Polynomial.eval₂_map, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.eval₂_one, Polynomial.eval₂_ofNat, RingHom.comp_apply,
    hrf, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat, hX]
  have hzq : qfPoly xL yL 1 = 0 := by
    have hhom := Stage2.qfPoly_homog (ofPSA zInfPS) xL yL 1
    rw [mul_one, show ofPSA zInfPS * xL = ofPSA xInfPS from mul_div_cancel₀ _ hz_ne,
      show ofPSA zInfPS * yL = ofPSA yInfPS from mul_div_cancel₀ _ hz_ne,
      ← Stage2.map_qfPoly, qfPoly_uInfPS, map_zero] at hhom
    exact (mul_eq_zero.mp hhom.symm).resolve_left (pow_ne_zero 4 hz_ne)
  unfold qfPoly at hzq; linear_combination hzq

theorem infL1Emb_affX :
    infL1Emb (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7])) =
      HahnSeries.ofPowerSeries ℤ AInfQ7 xInfPS / HahnSeries.ofPowerSeries ℤ AInfQ7 zInfPS := by
  change infL1Emb (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.root (Stage2.qfPolyY ℚ_[7]))) = _
  rw [Stage2.affToFuncField_root]; unfold infL1Emb; dsimp only; exact AdjoinRoot.lift_root _

theorem infL1Emb_affY :
    infL1Emb (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) =
      HahnSeries.ofPowerSeries ℤ AInfQ7 yInfPS / HahnSeries.ofPowerSeries ℤ AInfQ7 zInfPS := by
  change infL1Emb (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7]) Polynomial.X)) = _
  rw [Stage2.affToFuncField_of]; unfold infL1Emb; dsimp only
  rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_X _ _

theorem infL1Emb_toFuncField_Z7 (d : ℕ) (g : Stage2.V d ℤ_[7]) :
    infL1Emb (Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g)) =
      HahnSeries.ofPowerSeries ℤ AInfQ7 (evalV_InfPS d g) /
      (HahnSeries.ofPowerSeries ℤ AInfQ7 zInfPS) ^ d := by
  let ofPSA := HahnSeries.ofPowerSeries ℤ AInfQ7
  have hz_ne : ofPSA zInfPS ≠ 0 := fun h0 => not_isUnit_zero (ofPS_injective (h0.trans (map_zero _).symm) ▸ isUnit_zInfPS)
  change infL1Emb (Stage2.affToFuncField ℚ_[7] (Stage2.toAffFunc d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) g))) = _
  rw [Stage2.toAffFunc_apply, map_sum, map_sum, evalV_InfPS, Stage2.evalV, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hdeg := t.2.1
  have hsc : infL1Emb (Stage2.affToFuncField ℚ_[7] (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (algebraMap ℤ_[7] ℚ_[7] (g t)))) =
      HahnSeries.C (ofQ7AInfHom (algebraMap ℤ_[7] ℚ_[7] (g t))) := by
    change infL1Emb (Stage2.affToFuncField ℚ_[7] (AdjoinRoot.of (Stage2.qfPolyY ℚ_[7])
      (Polynomial.C (algebraMap ℤ_[7] ℚ_[7] (g t))))) = _
    rw [Stage2.affToFuncField_of]; unfold infL1Emb; dsimp only
    rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_C _ _
  have haffX : infL1Emb (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) =
      ofPSA xInfPS / ofPSA zInfPS := infL1Emb_affX
  have haffY : infL1Emb (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) =
      ofPSA yInfPS / ofPSA zInfPS := infL1Emb_affY
  simp only [Stage2.mapV, Algebra.smul_def, map_mul, map_pow, RingHom.comp_apply,
    ofPS_C, hsc, haffX, haffY]
  have hzpow : ofPSA zInfPS ^ d = ofPSA zInfPS ^ t.1.1 * ofPSA zInfPS ^ t.1.2.1 * ofPSA zInfPS ^ t.1.2.2 := by
    rw [← pow_add, ← pow_add, hdeg]
  rw [hzpow, div_pow, div_pow]
  dsimp only [ofPSA] at hz_ne ⊢
  field_simp [hz_ne]

/-- **Core Differential Matching at `L1 = 0`**:
`ofPS (zInfPS * invDQInfPS) * infL1Emb Q_X_func = -laurentDeriv (infL1Emb affY)`! -/
theorem infL1_omega2_mul_Q_X :
    HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS) * infL1Emb (Stage2.Q_X_func ℚ_[7]) =
      -laurentDeriv (infL1Emb (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7]))) := by
  set ofPSA := HahnSeries.ofPowerSeries ℤ AInfQ7
  have hz_ne : ofPSA zInfPS ≠ 0 := fun h0 => not_isUnit_zero (ofPS_injective (h0.trans (map_zero _).symm) ▸ isUnit_zInfPS)
  have hd := congrArg psDeriv qfPoly_uInfPS
  rw [psDeriv_qfPoly, psDeriv_zero] at hd
  have hdy : psDeriv yInfPS = 0 := psDeriv_one
  have hdz : psDeriv zInfPS = 1 - psDeriv xInfPS := by
    simp only [zInfPS, xInfPS, psDeriv_sub, psDeriv_X, psDeriv_one, sub_zero]
  have heul : qfDx xInfPS yInfPS zInfPS =
      psDeriv zInfPS * (qfDx xInfPS yInfPS zInfPS - qfDz xInfPS yInfPS zInfPS) := by
    rw [hdy, mul_zero, add_zero] at hd
    have hdx : psDeriv xInfPS = 1 - psDeriv zInfPS := by linear_combination hdz
    rw [hdx] at hd
    linear_combination hd
  have hqx_def : Stage2.Q_X_func ℚ_[7] =
      qfDx (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affX ℚ_[7]))
           (algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) (Stage2.affY ℚ_[7])) 1 := by
    unfold Stage2.Q_X_func Stage2.Q_X_aff qfDx
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  have hqx : infL1Emb (Stage2.Q_X_func ℚ_[7]) = ofPSA (qfDx xInfPS yInfPS zInfPS) / (ofPSA zInfPS) ^ 3 := by
    rw [hqx_def, Stage2.map_qfDx, map_one, infL1Emb_affX, infL1Emb_affY, Stage2.map_qfDx]
    change qfDx (ofPSA xInfPS / ofPSA zInfPS) (ofPSA yInfPS / ofPSA zInfPS) 1 =
      qfDx (ofPSA xInfPS) (ofPSA yInfPS) (ofPSA zInfPS) / ofPSA zInfPS ^ 3
    unfold qfDx; field_simp [hz_ne]
  rw [hqx, infL1Emb_affY, yInfPS, map_one, one_div, laurentDeriv_inv hz_ne, laurentDeriv_ofPS,
    neg_div, neg_neg, map_mul]
  have hinv_dq : ofPSA invDQInfPS * ofPSA (qfDx xInfPS yInfPS zInfPS - qfDz xInfPS yInfPS zInfPS) = 1 := by
    rw [← map_mul, invDQInfPS_mul, map_one]
  have hmul : ofPSA invDQInfPS * ofPSA (qfDx xInfPS yInfPS zInfPS) = ofPSA (psDeriv zInfPS) := by
    rw [heul, map_mul, mul_left_comm, hinv_dq, mul_one]
  field_simp [hz_ne]
  exact hmul

/-- **Exact `L1 = 0` Residue Formula (`resInfM3`)**:
For any `A, B ∈ V d ℤ_[7]` (`B` nonvanishing at `L1_spec`), `f_func = toFuncField d AQ7 / toFuncField d BQ7`,
`fInf = evalV_Ser5Z7 d A * (evalV_Ser5Z7 d B)⁻¹`, `r : ℕ`, `j : Fin 3`:
`AInfQ7.trace ((infL1Emb (f_func^r * etaRatioFunc j) * ofPS (zInfPS * invDQInfPS)).coeff (-1)) = resInfM3 (fInf.coeQ7 ^ r) j`! -/
theorem infL1_res_eta_eq_resInfM3 (d : ℕ) (A B : Stage2.V d ℤ_[7])
    (hB_inf : toAInfF7 (evalV_Ser5Z7 d B).s0 ≠ ⟨0, 0, 0, 0⟩) (r : ℕ) (j : Fin 3) :
    let f_func : Stage2.QfFuncField ℚ_[7] :=
      Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) /
      Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B)
    let fInf : Ser5Z7 := evalV_Ser5Z7 d A * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf
    AInfQ7.trace ((infL1Emb (f_func ^ r * etaRatioFunc j) *
      HahnSeries.ofPowerSeries ℤ AInfQ7 (zInfPS * invDQInfPS)).coeff (-1)) =
      resInfM3 (fInf.coeQ7 ^ r) j := by
  intro f_func fInf
  let ofPSA := HahnSeries.ofPowerSeries ℤ AInfQ7
  have hz_ne : ofPSA zInfPS ≠ 0 := fun h0 => not_isUnit_zero (ofPS_injective (h0.trans (map_zero _).symm) ▸ isUnit_zInfPS)
  have hB0_ne : PowerSeries.constantCoeff (evalV_InfPS d B) ≠ 0 := by
    have h0 := congrArg Ser5Q7.s0 (toSer5Q7_evalV_InfPS d B)
    change PowerSeries.coeff 0 (evalV_InfPS d B) = (evalV_Ser5Z7 d B).s0.coeQ7 at h0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, h0]
    intro hz
    have hzZ : (evalV_Ser5Z7 d B).s0 = 0 := AInfZ7.coeQ7_injective (hz.trans AInfZ7.coeQ7_zero.symm)
    apply hB_inf; rw [hzZ]; apply AInfF7.ext <;> simp [toAInfF7]
  have hB_u : IsUnit (evalV_InfPS d B) := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hB0_ne)
  let invB : PowerSeries AInfQ7 := hB_u.unit⁻¹.1
  let fInfPS : PowerSeries AInfQ7 := evalV_InfPS d A * invB
  have hB_inv_mul : evalV_InfPS d B * invB = 1 := hB_u.mul_val_inv
  have hto5_fInf : toSer5Q7 fInfPS = fInf.coeQ7 := by
    have h1 := congrArg toSer5Q7 hB_inv_mul
    rw [map_mul, map_one, toSer5Q7_evalV_InfPS] at h1
    have h2 : (evalV_Ser5Z7 d B).coeQ7 * (Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf).coeQ7 = 1 := by
      let coe5 : Ser5Z7 →+* Ser5Q7 :=
        { toFun := Ser5Z7.coeQ7
          map_one' := by apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_one, AInfZ7.coeQ7_zero]
          map_mul' := fun a b => by
            apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_mul, AInfZ7.coeQ7_add]
          map_zero' := by apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_zero]
          map_add' := fun a b => by apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_add] }
      change coe5 (evalV_Ser5Z7 d B) * coe5 (Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf) = coe5 1
      rw [← map_mul, Ser5Z7.mul_inv]
    have hinv_eq : toSer5Q7 invB = (Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf).coeQ7 := by
      calc toSer5Q7 invB = 1 * toSer5Q7 invB := (one_mul _).symm
        _ = ((Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf).coeQ7 * (evalV_Ser5Z7 d B).coeQ7) * toSer5Q7 invB := by
            rw [mul_comm (Ser5Z7.inv _ _).coeQ7, h2]
        _ = (Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf).coeQ7 * ((evalV_Ser5Z7 d B).coeQ7 * toSer5Q7 invB) := mul_assoc _ _ _
        _ = (Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf).coeQ7 := by rw [h1, mul_one]
    have hmul5 : (evalV_Ser5Z7 d A * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf).coeQ7 =
        (evalV_Ser5Z7 d A).coeQ7 * (Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf).coeQ7 := by
      apply Ser5Q7.ext <;> simp [Ser5Z7.coeQ7, AInfZ7.coeQ7_mul, AInfZ7.coeQ7_add]
    rw [map_mul, toSer5Q7_evalV_InfPS, hinv_eq, ← hmul5]
  have hf_emb : infL1Emb f_func = ofPSA fInfPS := by
    dsimp only [f_func]
    rw [map_div₀, infL1Emb_toFuncField_Z7, infL1Emb_toFuncField_Z7,
      div_div_div_cancel_right₀ (pow_ne_zero d hz_ne)]
    have hBL : ofPSA (evalV_InfPS d B) * ofPSA invB = 1 := by rw [← map_mul, hB_inv_mul, map_one]
    have hB_ne : ofPSA (evalV_InfPS d B) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hBL; exact zero_ne_one hBL
    rw [div_eq_iff hB_ne, map_mul, mul_assoc, mul_comm (ofPSA invB), hBL, mul_one]
  -- Simplify `infL1Emb (etaRatioFunc j) * ofPSA (zInfPS * invDQInfPS) = single (-3) 1 * ofPSA (etaInfPS j)`!
  have heta_emb : infL1Emb (etaRatioFunc j) * ofPSA (zInfPS * invDQInfPS) =
      HahnSeries.single (-3 : ℤ) 1 * ofPSA (etaInfPS j) := by
    have hden_C : infL1Emb (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (etaDen : ℚ_[7])) =
        HahnSeries.C (AInfQ7.ofQ7 (etaDen : ℚ_[7])) := by
      rw [IsScalarTower.algebraMap_apply ℚ_[7] (RatFunc ℚ_[7]) (Stage2.QfFuncField ℚ_[7])]
      change infL1Emb (AdjoinRoot.of (Stage2.qfPolyY_ratFunc ℚ_[7]) (algebraMap (Polynomial ℚ_[7]) (RatFunc ℚ_[7]) (Polynomial.C (etaDen : ℚ_[7])))) = _
      unfold infL1Emb; dsimp only
      rw [AdjoinRoot.lift_of, IsFractionRing.lift_algebraMap]; exact Polynomial.eval₂_C _ _
    have hL1_sum : ofPSA xInfPS + ofPSA yInfPS + ofPSA zInfPS = HahnSeries.single (1 : ℤ) 1 := by
      rw [← map_add, ← map_add, show xInfPS + yInfPS + zInfPS = PowerSeries.X by
        simp only [xInfPS, yInfPS, zInfPS]; ring, HahnSeries.ofPowerSeries_X]
    have hden_ne : (etaDen : ℚ_[7]) ≠ 0 := by norm_num [etaDen]
    have hdenA_ne : HahnSeries.C (Γ := ℤ) (AInfQ7.ofQ7 (etaDen : ℚ_[7])) ≠ 0 := fun h0 =>
      hden_ne (congrArg AInfQ7.c0 (by simpa using congrArg (fun s : LaurentSeries AInfQ7 => s.coeff 0) h0))
    have hden_inv : HahnSeries.C (Γ := ℤ) (AInfQ7.ofQ7 (etaDen : ℚ_[7])) *
        HahnSeries.C (AInfQ7.ofQ7 (etaDen : ℚ_[7])⁻¹) = 1 := by
      rw [← map_mul, show AInfQ7.ofQ7 (etaDen : ℚ_[7]) * AInfQ7.ofQ7 (etaDen : ℚ_[7])⁻¹ = 1 by
        apply AInfQ7.ext <;> simp [AInfQ7.ofQ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3,
          mul_inv_cancel₀ hden_ne], map_one]
    rw [etaRatioFunc, map_div₀, map_pEtaNum, map_mul, map_pow, map_add, map_add, map_one,
      infL1Emb_affX, infL1Emb_affY, hden_C]
    have hhom : pEtaNum j (ofPSA xInfPS / ofPSA zInfPS) (ofPSA yInfPS / ofPSA zInfPS) 1 =
        pEtaNum j (ofPSA xInfPS) (ofPSA yInfPS) (ofPSA zInfPS) / (ofPSA zInfPS) ^ 4 := by
      have h1 := pEtaNum_homog j (ofPSA zInfPS) (ofPSA xInfPS / ofPSA zInfPS) (ofPSA yInfPS / ofPSA zInfPS) 1
      rw [mul_div_cancel₀ _ hz_ne, mul_div_cancel₀ _ hz_ne, mul_one] at h1
      rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero 4 hz_ne)]
    have hsum_L1 : ofPSA xInfPS / ofPSA zInfPS + ofPSA yInfPS / ofPSA zInfPS + 1 =
        HahnSeries.single (1 : ℤ) 1 / ofPSA zInfPS := by
      rw [← hL1_sum]; field_simp [hz_ne]
    rw [hhom, hsum_L1, etaInfPS, map_mul, map_mul, map_mul, ofPS_C, map_pEtaNum]
    have hs1_ne : HahnSeries.single (1 : ℤ) (1 : AInfQ7) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have hs3 : (HahnSeries.single (1 : ℤ) (1 : AInfQ7)) ^ 3 * HahnSeries.single (-3 : ℤ) 1 = 1 := by
      rw [HahnSeries.single_pow, HahnSeries.single_mul_single]; simp [HahnSeries.single_zero_one]
    field_simp [hz_ne, hs1_ne, hdenA_ne]
    calc pEtaNum j (ofPSA xInfPS) (ofPSA yInfPS) (ofPSA zInfPS) * ofPSA invDQInfPS
        = (HahnSeries.C (AInfQ7.ofQ7 (etaDen : ℚ_[7])) * HahnSeries.C (AInfQ7.ofQ7 (etaDen : ℚ_[7])⁻¹)) *
          ((HahnSeries.single (1 : ℤ) 1) ^ 3 * HahnSeries.single (-3 : ℤ) 1) *
          pEtaNum j (ofPSA xInfPS) (ofPSA yInfPS) (ofPSA zInfPS) * ofPSA invDQInfPS := by
            rw [hden_inv, hs3, one_mul, one_mul]
      _ = _ := by ring
  rw [map_mul, map_pow, hf_emb, mul_assoc, heta_emb, ← map_pow,
    mul_left_comm (ofPSA (fInfPS ^ r)), ← map_mul, HahnSeries.coeff_single_mul, one_mul,
    show (-1 : ℤ) - -3 = ((2 : ℕ) : ℤ) by omega, ofPS_coeff_nat]
  have h2 : PowerSeries.coeff 2 (fInfPS ^ r * etaInfPS j) = (fInf.coeQ7 ^ r * ofSer5Q7 (etaSer j)).s2 := by
    have h := congrArg Ser5Q7.s2 (show toSer5Q7 (fInfPS ^ r * etaInfPS j) = fInf.coeQ7 ^ r * ofSer5Q7 (etaSer j) by
      rw [map_mul, map_pow, hto5_fInf, toSer5Q7_etaInfPS])
    exact h
  rw [h2]; rfl

end BdmtvSplitCartan13.Stage4

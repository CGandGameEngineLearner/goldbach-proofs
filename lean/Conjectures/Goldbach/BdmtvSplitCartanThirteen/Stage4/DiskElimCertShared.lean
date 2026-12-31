import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertGeom

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Shared Certifiers (`DiskElimCertShared`)

Zero-coupling reusable certifiers shared by ALL 11 disk certificates (`DiskElimCertsVacant1/2`,
`DiskElimCertsOcc1/2`):
1. `mkV3`, `modSer5ConstHom`, `toModSer5_t2PwQv`, `toModSer5_t3PwQv`, `certify_chowVA0`.
2. `toTruncSerQ7_P1/P2/P3`, `pt_le_divHom_k1/trunc3/P5_k2`, `mem_homSpace_vac`.
3. `certify_hensel_root`, `direct_T2_hensel`, `direct_tanRes_hensel`, `moving_chow_cubic_cert`.
4. `t2ChowW_ne_zero_of_mod7`, `t3ChowW_ne_zero_of_mod7`, `t2ChowW_pt_ne_zero_of_mod7`,
   `t3ChowW_pt_ne_zero_of_mod7`, `disjoint_R_eff_E`, `notMem_R_eff_pt`.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Classical Matrix Polynomial

/-! ## Section 1: Explicit Constructors & `RingHom` Projections -/

/-- Explicit degree-3 reduced-monomial constructor matching `MONS3` ordering. -/
def mkV3 {R : Type*} [CommRing R] (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : R) : Stage2.V 3 R :=
  fun e => match e.1.1, e.1.2.1, e.1.2.2 with
  | 3, 0, 0 => c0 | 2, 1, 0 => c1 | 2, 0, 1 => c2 | 1, 2, 0 => c3 | 1, 1, 1 => c4
  | 1, 0, 2 => c5 | 0, 3, 0 => c6 | 0, 2, 1 => c7 | 0, 1, 2 => c8 | 0, 0, 3 => c9
  | _, _, _ => 0

/-- Constant-term projection `ModSer5 →+* ModSer5` (`s ↦ ModSer5.ofConst s.c0`). -/
def modSer5ConstHom : ModSer5 →+* ModSer5 where
  toFun s := ModSer5.ofConst s.c0
  map_one' := by apply ModSer5.ext <;> rfl
  map_mul' a b := by apply ModSer5.ext <;> simp [ModSer5.ofConst, ModSer5.mul_c0]
  map_zero' := by apply ModSer5.ext <;> rfl
  map_add' a b := by apply ModSer5.ext <;> simp [ModSer5.ofConst]

/-- Projection `ModSerN 9 →+* ModSer5`. -/
def modSer9To5 (s : ModSerN 9) : ModSer5 :=
  ⟨s.coeff 0, s.coeff 1, s.coeff 2, s.coeff 3, s.coeff 4⟩

lemma toZMod_coeff0_of_ms5 {f : PowerSeries ℤ_[7]} {f5 : ModSer5}
    (hf : toModSer5 f = f5) : PadicInt.toZMod (PowerSeries.coeff 0 f) = mod5To7 f5.c0 := by
  rw [← hf, ← toZMod_comp_toZModPow 5 (by omega)]; rfl

lemma toZMod_coeff1_of_ms5 {f : PowerSeries ℤ_[7]} {f5 : ModSer5}
    (hf : toModSer5 f = f5) : PadicInt.toZMod (PowerSeries.coeff 1 f) = mod5To7 f5.c1 := by
  rw [← hf, ← toZMod_comp_toZModPow 5 (by omega)]; rfl

lemma toZMod_cc_of_ms5 {f : PowerSeries ℤ_[7]} {f5 : ModSer5}
    (hf : toModSer5 f = f5) : PadicInt.toZMod (PowerSeries.constantCoeff f) = mod5To7 f5.c0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact toZMod_coeff0_of_ms5 hf

lemma toZMod_evalPS_of_ms5 {f : PowerSeries ℤ_[7]} {f5 : ModSer5}
    (hf : toModSer5 f = f5) (m : ℤ_[7]) :
    PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) f) = mod5To7 f5.c0 := by
  rw [toZMod_evalPS]; exact toZMod_cc_of_ms5 hf

lemma coe_evalPS_ne_of_ms5 {f : PowerSeries ℤ_[7]} {f5 : ModSer5}
    (hf : toModSer5 f = f5) (hu : mod5To7 f5.c0 ≠ 0) (m : ℤ_[7]) :
    (evalPS (7 * m) (dvd_mul_right 7 m) f : ℚ_[7]) ≠ 0 := fun h0 => by
  have h7 := congrArg PadicInt.toZMod (PadicInt.coe_eq_zero.mp h0)
  rw [toZMod_evalPS_of_ms5 hf m, map_zero] at h7; exact hu h7

lemma toModSerN9_C_int (n : ℤ) : toModSerN 9 (PowerSeries.C (n : ℤ_[7])) = (n : ModSerN 9) := by
  rw [map_intCast (PowerSeries.C (R := ℤ_[7])) n, map_intCast]

lemma toModSerN9_evalV_PS_int {d : ℕ} (f : Stage2.V d ℤ) (R : Disk11) :
    toModSerN 9 (evalV_PS d (Stage2.mapV d (Int.castRingHom ℤ_[7]) f) R) =
      Stage2.evalV d (Stage2.mapV d (Int.castRingHom (ModSerN 9)) f)
        (coordsN9 R).1 (coordsN9 R).2.1 (coordsN9 R).2.2 := by
  rcases toModSerN9_coords R with ⟨hx, hy, hz⟩
  rw [evalV_PS, Stage2.mapV_evalV, hx, hy, hz]
  congr 1; funext e; simp only [Stage2.mapV, eq_intCast]; exact toModSerN9_C_int (f e)

lemma toModSer5_derivPS (f : PowerSeries ℤ_[7]) (f9 : ModSerN 9) (hf : toModSerN 9 f = f9) :
    toModSer5 (derivPS f) = ⟨f9.coeff 1, 2 * f9.coeff 2, 3 * f9.coeff 3, 4 * f9.coeff 4, 5 * f9.coeff 5⟩ := by
  have hc : ∀ (r : ℕ) (hr : r < 5), PadicInt.toZModPow 5 (PowerSeries.coeff r (derivPS f)) =
      ((r + 1 : ℕ) : ZMod (7 ^ 5)) * f9.coeff ⟨r + 1, by omega⟩ := fun r hr => by
    rw [coeff_derivPS, map_mul, map_natCast, ← hf]; rfl
  apply ModSer5.ext
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 0 (derivPS f)) = _; rw [hc 0 (by omega)]; norm_num
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 1 (derivPS f)) = _; rw [hc 1 (by omega)]; norm_num
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 2 (derivPS f)) = _; rw [hc 2 (by omega)]; norm_num
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 3 (derivPS f)) = _; rw [hc 3 (by omega)]; norm_num
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 4 (derivPS f)) = _; rw [hc 4 (by omega)]; norm_num

lemma toModSer5_evalV_PS_const {d : ℕ} (F : Stage2.V d (PowerSeries ℤ_[7])) (F5 : Stage2.V d ModSer5)
    (hF5 : ∀ e, toModSer5 (F e) = F5 e) (R : Disk11) :
    toModSer5 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) =
      Stage2.evalV d (Stage2.mapV d modSer5ConstHom F5) (diskX5 R) (diskY5 R) (diskZ5 R) := by
  rcases toModSer5_coords R with ⟨hx, hy, hz⟩
  rw [evalV_PS, Stage2.mapV_evalV, hx, hy, hz]
  congr 1; funext e; simp only [Stage2.mapV, modSer5ConstHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← hF5 e]
  apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst, PowerSeries.coeff_zero_eq_constantCoeff]

lemma toModSer5_C_int (n : ℤ) : toModSer5 (PowerSeries.C (n : ℤ_[7])) = (n : ModSer5) := by
  rw [map_intCast (PowerSeries.C (R := ℤ_[7])) n, map_intCast]

lemma toModSer5_C_eval_v3 (f : Stage2.V 3 ℤ) :
    Stage2.mapV 3 toModSer5 (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) =
      Stage2.mapV 3 (Int.castRingHom ModSer5) f := by
  funext e; simp only [Stage2.mapV, eq_intCast]; exact toModSer5_C_int (f e)

lemma evalV_mapV_Q7_evalPS {d : ℕ} (F : Stage2.V d (PowerSeries ℤ_[7])) (m : ℤ_[7])
    (x y z : ℤ_[7]) :
    Stage2.evalV d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7])
      (Stage2.mapV d (evalPS (7 * m) (dvd_mul_right 7 m)) F)) (x : ℚ_[7]) (y : ℚ_[7]) (z : ℚ_[7]) =
      ((Stage2.evalV d (Stage2.mapV d (evalPS (7 * m) (dvd_mul_right 7 m)) F) x y z : ℤ_[7]) : ℚ_[7]) :=
  (Stage2.mapV_evalV d (algebraMap ℤ_[7] ℚ_[7]) _ x y z).symm

lemma evalV_evalPS_P0 {d : ℕ} (F : Stage2.V d (PowerSeries ℤ_[7])) (m : ℤ_[7]) :
    Stage2.evalV d (Stage2.mapV d (evalPS (7 * m) (dvd_mul_right 7 m)) F) 1 0 0 =
      evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV d F 1 0 0) := by
  rw [Stage2.mapV_evalV, map_one, map_zero]

lemma evalV_evalPS_disk {d : ℕ} (F : Stage2.V d (PowerSeries ℤ_[7])) (Q : Disk11) (m : ℤ_[7]) :
    Stage2.evalV d (Stage2.mapV d (evalPS (7 * m) (dvd_mul_right 7 m)) F)
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 =
      evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV d F (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) := by
  rw [Stage2.mapV_evalV]; rfl

/-! ## Section 2: Fast `ModSer5` Certifiers for `T₂` / `T₃` (`Pw`, `Qv`, `chowVA`) -/

lemma toModSer5_t2DenW (Q : Disk11) :
    toModSer5 (t2DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) =
      t2DenW (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  simp only [t2DenW, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]

lemma toModSer5_t2PwQv (Q : Disk11) (lam : ℤ) (invD5 : ModSer5)
    (hinvD : t2DenW (diskX5 Q) (diskY5 Q) (diskZ5 Q) * invD5 = 1)
    (pw5 qv5 : Fin 3 → ModSer5)
    (hpw : ∀ i : Fin 3,
      let x := diskX5 Q; let y := diskY5 Q; let z := diskZ5 Q
      let L : ModSer5 := (lam : ModSer5)
      (![-(t2E3yw x y z + L * qcT2M12w x y z + L ^ 2 * qcT2M21w x y z + L ^ 3 * t2E3w x y z) * invD5,
         (t2E2yw x y z + L * qcT2M11w x y z + L ^ 2 * t2E2w x y z) * invD5,
         -(t2E1yw x y z + L * t2E1w x y z) * invD5] : Fin 3 → ModSer5) i = pw5 i)
    (hqv : ∀ i : Fin 3,
      let x := diskX5 Q; let y := diskY5 Q; let z := diskZ5 Q
      let L : ModSer5 := (lam : ModSer5)
      (![(qcT2M12w x y z + 2 * L * qcT2M21w x y z + 3 * L ^ 2 * t2E3w x y z) * invD5,
         -(qcT2M11w x y z + 2 * L * t2E2w x y z) * invD5,
         t2E1w x y z * invD5] : Fin 3 → ModSer5) i = qv5 i) :
    (∀ i : Fin 3, toModSer5 (t2PwPS Q lam i) = pw5 i) ∧
    (∀ i : Fin 3, toModSer5 (t2QvPS Q lam i) = qv5 i) := by
  have hi := toModSer5_invUnitPS_of_mul _ (t2DenW_toZMod_ne_zero Q) invD5 (by rw [toModSer5_t2DenW]; exact hinvD)
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  have hL : toModSer5 (PowerSeries.C (lam : ℤ_[7])) = (lam : ModSer5) := toModSer5_C_int lam
  have he1y : toModSer5 (t2E1yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2E1yw (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
    simp only [t2E1yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have he1z : toModSer5 (t2E1w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2E1w (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
    simp only [t2E1w, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have he2y : toModSer5 (t2E2yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2E2yw (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
    simp only [t2E2yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have he2z : toModSer5 (t2E2w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2E2w (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
    simp only [t2E2w, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have hm11 : toModSer5 (qcT2M11w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = qcT2M11w (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
    simp only [qcT2M11w, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy, hz]
  have he3y : toModSer5 (t2E3yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2E3yw (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
    simp only [t2E3yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have hm12 : toModSer5 (qcT2M12w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = qcT2M12w (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
    simp only [qcT2M12w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have hm21 : toModSer5 (qcT2M21w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = qcT2M21w (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
    simp only [qcT2M21w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  have he3z : toModSer5 (t2E3w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = t2E3w (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
    simp only [t2E3w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hx, hy, hz]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [← hpw i]; fin_cases i
    · change toModSer5 (-(t2E3yw _ _ _ + _ + _ + _) * _) = _
      simp only [map_mul, map_neg, map_add, map_pow, he3y, hm12, hm21, he3z, hL, hi]; rfl
    · change toModSer5 ((t2E2yw _ _ _ + _ + _) * _) = _
      simp only [map_mul, map_add, map_pow, he2y, hm11, he2z, hL, hi]; rfl
    · change toModSer5 (-(t2E1yw _ _ _ + _) * _) = _
      simp only [map_mul, map_neg, map_add, he1y, he1z, hL, hi]; rfl
  · rw [← hqv i]; fin_cases i
    · change toModSer5 ((qcT2M12w _ _ _ + _ + _) * _) = _
      simp only [map_mul, map_add, map_pow, map_ofNat, hm12, hm21, he3z, hL, hi]; rfl
    · change toModSer5 (-(qcT2M11w _ _ _ + _) * _) = _
      simp only [map_mul, map_neg, map_add, map_ofNat, hm11, he2z, hL, hi]; rfl
    · change toModSer5 (t2E1w _ _ _ * _) = _
      simp only [map_mul, he1z, hi]; rfl

lemma toModSer5_qcEvalDeg5 (cs : Fin 18 → ℤ) (Q : Disk11) :
    toModSer5 (qcEvalDeg5 cs (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) =
      qcEvalDeg5 cs (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  rw [map_qcEvalDeg5_fn toModSer5 (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _), hx, hy, hz]

lemma toModSer5_t3PwQv (Q : Disk11) (lam : ℤ) (g5 : Fin 15 → ModSer5) (invD5 : ModSer5)
    (hinvD : qcEvalDeg5 (qcT3CwVec 0) (diskX5 Q) (diskY5 Q) (diskZ5 Q) * invD5 = 1)
    (hg5 : ∀ k : Fin 15, qcEvalDeg5 (qcT3CwVec k) (diskX5 Q) (diskY5 Q) (diskZ5 Q) * invD5 = g5 k)
    (pw5 qv5 : Fin 4 → ModSer5)
    (hpw : ∀ i : Fin 4,
      let L : ModSer5 := (lam : ModSer5)
      (![g5 14 + L * g5 13 + L ^ 2 * g5 11 + L ^ 3 * g5 8 + L ^ 4 * g5 4,
         -(g5 12 + L * g5 10 + L ^ 2 * g5 7 + L ^ 3 * g5 3),
         g5 9 + L * g5 6 + L ^ 2 * g5 2,
         -(g5 5 + L * g5 1)] : Fin 4 → ModSer5) i = pw5 i)
    (hqv : ∀ i : Fin 4,
      let L : ModSer5 := (lam : ModSer5)
      (![-(g5 13 + 2 * L * g5 11 + 3 * L ^ 2 * g5 8 + 4 * L ^ 3 * g5 4),
         g5 10 + 2 * L * g5 7 + 3 * L ^ 2 * g5 3,
         -(g5 6 + 2 * L * g5 2),
         g5 1] : Fin 4 → ModSer5) i = qv5 i) :
    (∀ i : Fin 4, toModSer5 (t3PwPS Q lam i) = pw5 i) ∧
    (∀ i : Fin 4, toModSer5 (t3QvPS Q lam i) = qv5 i) := by
  have hi := toModSer5_invUnitPS_of_mul _ (t3DenW_toZMod_ne_zero Q) invD5
    (by unfold qcT3DenW; rw [toModSer5_qcEvalDeg5]; exact hinvD)
  have hL : toModSer5 (PowerSeries.C (lam : ℤ_[7])) = (lam : ModSer5) := toModSer5_C_int lam
  have hg : ∀ k : Fin 15, toModSer5 (qcEvalDeg5 (qcT3CwVec k) (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS *
      invUnitPS (qcT3DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) (t3DenW_toZMod_ne_zero Q)) =
      g5 k := fun k => by rw [map_mul, toModSer5_qcEvalDeg5, hi, hg5 k]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [← hpw i]; fin_cases i
    · change toModSer5 (_ + _ + _ + _ + _) = _; simp only [map_add, map_mul, map_pow, hL, hg]; rfl
    · change toModSer5 (-(_ + _ + _ + _)) = _; simp only [map_neg, map_add, map_mul, map_pow, hL, hg]; rfl
    · change toModSer5 (_ + _ + _) = _; simp only [map_add, map_mul, map_pow, hL, hg]; rfl
    · change toModSer5 (-(_ + _)) = _; simp only [map_neg, map_add, map_mul, hL, hg]; rfl
  · rw [← hqv i]; fin_cases i
    · change toModSer5 (-(_ + _ + _ + _)) = _; simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, hL, hg]; rfl
    · change toModSer5 (_ + _ + _) = _; simp only [map_add, map_mul, map_pow, map_ofNat, hL, hg]; rfl
    · change toModSer5 (-(_ + _)) = _; simp only [map_neg, map_add, map_mul, map_ofNat, hL, hg]; rfl
    · exact hg 1

/-- Universal `r = 0` `chowVA` certifier from `pw5`, `qv5`, `invDisc5`, `va5`. -/
lemma certify_chowVA0 {d : ℕ} (Pw Qv : Fin d → PowerSeries ℤ_[7])
    (pw5 qv5 : Fin d → ModSer5) (invDisc5 : ModSer5) (va5 : Fin d → ModSer5)
    (hPw : ∀ i, toModSer5 (Pw i) = pw5 i) (hQv : ∀ i, toModSer5 (Qv i) = qv5 i)
    (hinv : (quotMulMat pw5 (quotDeriv pw5)).det * invDisc5 = 1)
    (hva : ∀ i, invDisc5 * quotAdj pw5 (quotDeriv pw5) qv5 i = va5 i) :
    ∃ (hD_unit : PadicInt.toZMod (PowerSeries.coeff 0 (quotMulMat Pw (quotDeriv Pw)).det) ≠ 0),
      let vA := chowVA 0 Pw Qv (fun _ h => by omega) hD_unit (fun _ _ h => by omega)
      (∀ i, toModSer5 (vA i) = va5 i) ∧
      (∀ m : ℤ_[7],
        let ev := evalPS (7 * m) (dvd_mul_right 7 m)
        (quotMulMat (ev ∘ Pw) (quotDeriv (ev ∘ Pw))).det ≠ 0 ∧
        quotMul (ev ∘ Pw) (quotDeriv (ev ∘ Pw)) (ev ∘ vA) = ev ∘ Qv) := by
  have hPw_eq : toModSer5 ∘ Pw = pw5 := funext hPw
  have hQv_eq : toModSer5 ∘ Qv = qv5 := funext hQv
  have hder : toModSer5 ∘ quotDeriv Pw = quotDeriv pw5 := by
    funext i; simp only [Function.comp, quotDeriv]; split_ifs <;> simp [hPw]
  have hdet5 : toModSer5 (quotMulMat Pw (quotDeriv Pw)).det = (quotMulMat pw5 (quotDeriv pw5)).det := by
    have hm := map_quotMulMat toModSer5 Pw (quotDeriv Pw)
    rw [hPw_eq, hder] at hm; rw [← hm]
    change _ = (toModSer5.mapMatrix _).det; exact RingHom.map_det toModSer5 (quotMulMat Pw (quotDeriv Pw))
  have hdet_u : mod5To7 (quotMulMat pw5 (quotDeriv pw5)).det.c0 ≠ 0 := fun h0 => by
    have h1 := congrArg (fun s : ModSer5 => mod5To7 s.c0) hinv
    rw [ModSer5.mul_c0, map_mul, h0, zero_mul] at h1
    exact (by decide : (0 : ZMod 7) ≠ 1) h1
  have hD_unit : PadicInt.toZMod (PowerSeries.coeff 0 (quotMulMat Pw (quotDeriv Pw)).det) ≠ 0 := by
    rw [toZMod_coeff0_of_ms5 hdet5]; exact hdet_u
  have hmul_ps : quotMul Pw (quotDeriv Pw) (chowVA 0 Pw Qv (fun _ h => by omega) hD_unit (fun _ _ h => by omega)) = Qv := by
    have hdiv0 : ∀ f : PowerSeries ℤ_[7], divXPowPS 0 f (fun _ h => by omega) = f := fun f => by
      apply PowerSeries.ext; intro n; rw [coeff_divXPowPS, add_zero]
    let u := invUnitPS (divXPowPS 0 (quotMulMat Pw (quotDeriv Pw)).det (fun _ h => by omega))
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hD_unit)
    have hv_eq : chowVA 0 Pw Qv (fun _ h => by omega) hD_unit (fun _ _ h => by omega) =
        u • quotAdj Pw (quotDeriv Pw) Qv := by funext j; simp [chowVA, u, hdiv0]
    rw [hv_eq, ← quotMulMat_mulVec, Matrix.mulVec_smul, quotMulMat_mulVec, quotMul_quotAdj, smul_smul]
    have hu1 : u * (quotMulMat Pw (quotDeriv Pw)).det = 1 := by
      simpa [u, hdiv0] using invUnitPS_mul (divXPowPS 0 (quotMulMat Pw (quotDeriv Pw)).det (fun _ h => by omega))
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hD_unit)
    rw [hu1, one_smul]
  refine ⟨hD_unit, fun i => ?_, fun m => ?_⟩
  · have hmul5 : quotMul pw5 (quotDeriv pw5) (toModSer5 ∘ chowVA 0 Pw Qv (fun _ h => by omega) hD_unit (fun _ _ h => by omega)) = qv5 := by
      funext j
      have h1 := congrFun (map_quotMul toModSer5 Pw (quotDeriv Pw) (chowVA 0 Pw Qv (fun _ h => by omega) hD_unit (fun _ _ h => by omega))) j
      rw [hPw_eq, hder] at h1
      exact h1.symm.trans ((congrArg toModSer5 (congrFun hmul_ps j)).trans (hQv j))
    have hvec : (quotMulMat pw5 (quotDeriv pw5)).adjugate *ᵥ
        (quotMulMat pw5 (quotDeriv pw5) *ᵥ (toModSer5 ∘ chowVA 0 Pw Qv (fun _ h => by omega) hD_unit (fun _ _ h => by omega))) =
        quotAdj pw5 (quotDeriv pw5) qv5 := by
      rw [quotMulMat_mulVec, hmul5]; rfl
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hvec
    have hsc := congrFun (congrArg (invDisc5 • ·) hvec) i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp] at hsc
    rw [← mul_assoc, mul_comm invDisc5, hinv, one_mul] at hsc
    exact hsc.trans (hva i)
  · intro ev
    have hdet_m : ev (quotMulMat Pw (quotDeriv Pw)).det ≠ 0 := fun h0 => by
      have h7 := congrArg PadicInt.toZMod h0
      rw [toZMod_evalPS_of_ms5 hdet5 m, map_zero] at h7; exact hdet_u h7
    have hder_m : ev ∘ quotDeriv Pw = quotDeriv (ev ∘ Pw) := by
      ext i; simp only [Function.comp, quotDeriv]; split_ifs <;> simp
    have hdet_eq : (quotMulMat (ev ∘ Pw) (quotDeriv (ev ∘ Pw))).det = ev (quotMulMat Pw (quotDeriv Pw)).det := by
      have hm := map_quotMulMat ev Pw (quotDeriv Pw)
      rw [hder_m] at hm; rw [← hm]
      change (ev.mapMatrix _).det = _; exact (RingHom.map_det ev (quotMulMat Pw (quotDeriv Pw))).symm
    refine ⟨hdet_eq.symm ▸ hdet_m, ?_⟩
    funext i
    have h1 := congrFun (map_quotMul ev Pw (quotDeriv Pw) (chowVA 0 Pw Qv (fun _ h => by omega) hD_unit (fun _ _ h => by omega))) i
    rw [hder_m] at h1
    exact h1.symm.trans (congrArg ev (congrFun hmul_ps i))

/-! ## Section 3: Exact Rational `TruncSerQ` & `homSpace` Verifiers -/

def wQ_P1 : TruncSerQ 3 := ⟨![0, 0, -1]⟩
def wQ_P2 : TruncSerQ 3 := ⟨![0, -1, -2]⟩
def wQ_P3 : TruncSerQ 3 := ⟨![1, (1 : ℚ) / 2, (1 : ℚ) / 2]⟩

private lemma truncSerQ3_mul_coeff (a b : TruncSerQ 3) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 ∧
    (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 ∧
    (a * b).coeff 2 = a.coeff 0 * b.coeff 2 + a.coeff 1 * b.coeff 1 + a.coeff 2 * b.coeff 0 := by
  refine ⟨?_, ?_, ?_⟩
  · change (TruncSerQ.prod a b).coeff 0 = _; simp [TruncSerQ.prod]
  · change (TruncSerQ.prod a b).coeff 1 = _; simp [TruncSerQ.prod, Fin.sum_univ_succ]
  · change (TruncSerQ.prod a b).coeff 2 = _; simp [TruncSerQ.prod, Fin.sum_univ_succ]; ring

private lemma truncSerQ3_one_coeff :
    (1 : TruncSerQ 3).coeff 0 = 1 ∧ (1 : TruncSerQ 3).coeff 1 = 0 ∧ (1 : TruncSerQ 3).coeff 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

private lemma truncSerQ3_two_coeff :
    (2 : TruncSerQ 3).coeff 0 = 2 ∧ (2 : TruncSerQ 3).coeff 1 = 0 ∧ (2 : TruncSerQ 3).coeff 2 = 0 := by
  have ha : ∀ (a b : TruncSerQ 3) (i : Fin 3), (a + b).coeff i = a.coeff i + b.coeff i := fun _ _ _ => rfl
  rw [← one_add_one_eq_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, truncSerQ3_one_coeff.1]; norm_num
  · rw [ha, truncSerQ3_one_coeff.2.1]; norm_num
  · rw [ha, truncSerQ3_one_coeff.2.2]; norm_num

private lemma truncSerQ3_three_coeff :
    (3 : TruncSerQ 3).coeff 0 = 3 ∧ (3 : TruncSerQ 3).coeff 1 = 0 ∧ (3 : TruncSerQ 3).coeff 2 = 0 := by
  have ha : ∀ (a b : TruncSerQ 3) (i : Fin 3), (a + b).coeff i = a.coeff i + b.coeff i := fun _ _ _ => rfl
  rw [show (3 : TruncSerQ 3) = 2 + 1 by norm_num]
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, truncSerQ3_two_coeff.1, truncSerQ3_one_coeff.1]; norm_num
  · rw [ha, truncSerQ3_two_coeff.2.1, truncSerQ3_one_coeff.2.1]; norm_num
  · rw [ha, truncSerQ3_two_coeff.2.2, truncSerQ3_one_coeff.2.2]; norm_num

private lemma truncSerQ3_eq_zero_of_coeffs (a : TruncSerQ 3)
    (h0 : a.coeff 0 = 0) (h1 : a.coeff 1 = 0) (h2 : a.coeff 2 = 0) : a = 0 := by
  apply TruncSerQ.ext; funext i; fin_cases i <;> assumption

private lemma truncSerQ3_eval_qfPoly (x y z : TruncSerQ 3) :
    qfPoly x y z = 0 ↔
    (let x0 := x.coeff 0; let x1 := x.coeff 1; let x2 := x.coeff 2
     let y0 := y.coeff 0; let y1 := y.coeff 1; let y2 := y.coeff 2
     let z0 := z.coeff 0; let z1 := z.coeff 1; let z2 := z.coeff 2
     (x0 ^ 3 * z0 - x0 ^ 2 * y0 ^ 2 - 3 * x0 ^ 2 * z0 ^ 2 + x0 * y0 ^ 3 +
      2 * x0 * y0 * z0 ^ 2 + x0 * z0 ^ 3 + y0 ^ 2 * z0 ^ 2 - 3 * y0 * z0 ^ 3 + z0 ^ 4 = 0) ∧
     (x0 ^ 3 * z1 + 3 * x0 ^ 2 * x1 * z0 - (2 * x0 * x1 * y0 ^ 2 + 2 * x0 ^ 2 * y0 * y1) -
      3 * (2 * x0 * x1 * z0 ^ 2 + 2 * x0 ^ 2 * z0 * z1) + (x1 * y0 ^ 3 + 3 * x0 * y0 ^ 2 * y1) +
      2 * (x1 * y0 * z0 ^ 2 + x0 * y1 * z0 ^ 2 + 2 * x0 * y0 * z0 * z1) + (x1 * z0 ^ 3 + 3 * x0 * z0 ^ 2 * z1) +
      (2 * y0 * y1 * z0 ^ 2 + 2 * y0 ^ 2 * z0 * z1) - 3 * (y1 * z0 ^ 3 + 3 * y0 * z0 ^ 2 * z1) + 4 * z0 ^ 3 * z1 = 0) ∧
     (x0 ^ 3 * z2 + 3 * x0 ^ 2 * x1 * z1 + (3 * x0 ^ 2 * x2 + 3 * x0 * x1 ^ 2) * z0 -
      ((2 * x0 * x2 + x1 ^ 2) * y0 ^ 2 + 4 * x0 * x1 * y0 * y1 + x0 ^ 2 * (2 * y0 * y2 + y1 ^ 2)) -
      3 * ((2 * x0 * x2 + x1 ^ 2) * z0 ^ 2 + 4 * x0 * x1 * z0 * z1 + x0 ^ 2 * (2 * z0 * z2 + z1 ^ 2)) +
      (x2 * y0 ^ 3 + 3 * x1 * y0 ^ 2 * y1 + x0 * (3 * y0 ^ 2 * y2 + 3 * y0 * y1 ^ 2)) +
      2 * (x2 * y0 * z0 ^ 2 + x1 * (y1 * z0 ^ 2 + 2 * y0 * z0 * z1) +
           x0 * (y2 * z0 ^ 2 + 2 * y1 * z0 * z1 + y0 * (2 * z0 * z2 + z1 ^ 2))) +
      (x2 * z0 ^ 3 + 3 * x1 * z0 ^ 2 * z1 + x0 * (3 * z0 ^ 2 * z2 + 3 * z0 * z1 ^ 2)) +
      ((2 * y0 * y2 + y1 ^ 2) * z0 ^ 2 + 4 * y0 * y1 * z0 * z1 + y0 ^ 2 * (2 * z0 * z2 + z1 ^ 2)) -
      3 * (y2 * z0 ^ 3 + 3 * y1 * z0 ^ 2 * z1 + y0 * (3 * z0 ^ 2 * z2 + 3 * z0 * z1 ^ 2)) +
      (4 * z0 ^ 3 * z2 + 6 * z0 ^ 2 * z1 ^ 2) = 0)) := by
  have hm := truncSerQ3_mul_coeff
  have ha : ∀ (a b : TruncSerQ 3) (i : Fin 3), (a + b).coeff i = a.coeff i + b.coeff i := fun _ _ _ => rfl
  have hs : ∀ (a b : TruncSerQ 3) (i : Fin 3), (a - b).coeff i = a.coeff i - b.coeff i :=
    fun a b i => (sub_eq_add_neg (a.coeff i) (b.coeff i)).symm
  have hz : ∀ i : Fin 3, (0 : TruncSerQ 3).coeff i = 0 := fun _ => rfl
  have h2 := truncSerQ3_two_coeff
  have h3 := truncSerQ3_three_coeff
  have hp2 : ∀ a : TruncSerQ 3, (a ^ 2).coeff 0 = a.coeff 0 ^ 2 ∧
      (a ^ 2).coeff 1 = 2 * a.coeff 0 * a.coeff 1 ∧
      (a ^ 2).coeff 2 = 2 * a.coeff 0 * a.coeff 2 + a.coeff 1 ^ 2 := fun a => by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [sq]; simp only [(hm a a).1, (hm a a).2.1, (hm a a).2.2]; ring)
  have hp3 : ∀ a : TruncSerQ 3, (a ^ 3).coeff 0 = a.coeff 0 ^ 3 ∧
      (a ^ 3).coeff 1 = 3 * a.coeff 0 ^ 2 * a.coeff 1 ∧
      (a ^ 3).coeff 2 = 3 * a.coeff 0 ^ 2 * a.coeff 2 + 3 * a.coeff 0 * a.coeff 1 ^ 2 := fun a => by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [pow_succ]; simp only [(hm _ _).1, (hm _ _).2.1, (hm _ _).2.2, (hp2 a).1, (hp2 a).2.1, (hp2 a).2.2]; ring
  have hp4 : ∀ a : TruncSerQ 3, (a ^ 4).coeff 0 = a.coeff 0 ^ 4 ∧
      (a ^ 4).coeff 1 = 4 * a.coeff 0 ^ 3 * a.coeff 1 ∧
      (a ^ 4).coeff 2 = 4 * a.coeff 0 ^ 3 * a.coeff 2 + 6 * a.coeff 0 ^ 2 * a.coeff 1 ^ 2 := fun a => by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [pow_succ]; simp only [(hm _ _).1, (hm _ _).2.1, (hm _ _).2.2, (hp3 a).1, (hp3 a).2.1, (hp3 a).2.2]; ring
  constructor
  · intro h; refine ⟨?_, ?_, ?_⟩
    · have h0 := congrArg (fun s : TruncSerQ 3 => s.coeff 0) h
      unfold qfPoly at h0; simp only [ha, hs, hz, (hm _ _).1, (hp2 _).1, (hp3 _).1, (hp4 _).1, h2.1, h3.1] at h0
      exact h0
    · have h1 := congrArg (fun s : TruncSerQ 3 => s.coeff 1) h
      unfold qfPoly at h1
      simp only [ha, hs, hz, (hm _ _).1, (hm _ _).2.1, (hp2 _).1, (hp2 _).2.1, (hp3 _).1, (hp3 _).2.1,
        (hp4 _).2.1, h2.1, h2.2.1, h3.1, h3.2.1] at h1
      linear_combination h1
    · have h2' := congrArg (fun s : TruncSerQ 3 => s.coeff 2) h
      unfold qfPoly at h2'
      simp only [ha, hs, hz, (hm _ _).1, (hm _ _).2.1, (hm _ _).2.2, (hp2 _).1, (hp2 _).2.1, (hp2 _).2.2,
        (hp3 _).1, (hp3 _).2.1, (hp3 _).2.2, (hp4 _).2.2,
        h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2] at h2'
      linear_combination h2'
  · rintro ⟨h0, h1, h2'⟩
    refine truncSerQ3_eq_zero_of_coeffs _ ?_ ?_ ?_
    · unfold qfPoly; simp only [ha, hs, (hm _ _).1, (hp2 _).1, (hp3 _).1, (hp4 _).1, h2.1, h3.1]; exact h0
    · unfold qfPoly
      simp only [ha, hs, (hm _ _).1, (hm _ _).2.1, (hp2 _).1, (hp2 _).2.1, (hp3 _).1, (hp3 _).2.1,
        (hp4 _).2.1, h2.1, h2.2.1, h3.1, h3.2.1]
      linear_combination h1
    · unfold qfPoly
      simp only [ha, hs, (hm _ _).1, (hm _ _).2.1, (hm _ _).2.2, (hp2 _).1, (hp2 _).2.1, (hp2 _).2.2,
        (hp3 _).1, (hp3 _).2.1, (hp3 _).2.2, (hp4 _).2.2,
        h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2]
      linear_combination h2'

lemma toTruncSerQ7_P1 :
    toTruncSerQ7Hom 3 (diskSpec .P1).xPS = truncSerQToQ7 3 wQ_P1 ∧
    toTruncSerQ7Hom 3 (diskSpec .P1).yPS = truncSerQToQ7 3 1 ∧
    toTruncSerQ7Hom 3 (diskSpec .P1).zPS = truncSerQToQ7 3 (TruncSerQ.lin 3 0) := by
  have hx := toTruncSerQ7_implicitPS_eq (by omega : 0 < 3) (diskSpec .P1) wQ_P1
    (by simp [wQ_P1, diskSpec, DiskSpec.w0])
    (by simp only [diskSpec, map_zero, ZMod.val_zero, Nat.cast_zero]
        rw [truncSerQ3_eval_qfPoly]; simp [wQ_P1, TruncSerQ.lin, truncSerQ3_one_coeff])
    (by simp [diskSpec])
  refine ⟨hx, by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW], ?_⟩
  apply TruncSerQ7.ext; funext i; change ((PowerSeries.coeff i.1 (PowerSeries.C (0 : ℤ_[7]) + PowerSeries.X) : ℤ_[7]) : ℚ_[7]) = _
  rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  fin_cases i <;> simp [truncSerQToQ7, TruncSerQ.lin]

lemma toTruncSerQ7_P2 :
    toTruncSerQ7Hom 3 (diskSpec .P2).xPS = truncSerQToQ7 3 1 ∧
    toTruncSerQ7Hom 3 (diskSpec .P2).yPS = truncSerQToQ7 3 (TruncSerQ.lin 3 1) ∧
    toTruncSerQ7Hom 3 (diskSpec .P2).zPS = truncSerQToQ7 3 wQ_P2 := by
  have hz := toTruncSerQ7_implicitPS_eq (by omega : 0 < 3) (diskSpec .P2) wQ_P2
    (by simp [wQ_P2, diskSpec, DiskSpec.w0])
    (by simp only [diskSpec, map_one, ZMod.val_one, Nat.cast_one]
        rw [truncSerQ3_eval_qfPoly]; simp [wQ_P2, TruncSerQ.lin, truncSerQ3_one_coeff]; norm_num)
    (by simp [diskSpec, ZMod.val_one])
  refine ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW], ?_, hz⟩
  apply TruncSerQ7.ext; funext i; change ((PowerSeries.coeff i.1 (PowerSeries.C (1 : ℤ_[7]) + PowerSeries.X) : ℤ_[7]) : ℚ_[7]) = _
  rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  fin_cases i <;> simp [truncSerQToQ7, TruncSerQ.lin]

lemma toTruncSerQ7_P3 :
    toTruncSerQ7Hom 3 (diskSpec .P3).xPS = truncSerQToQ7 3 1 ∧
    toTruncSerQ7Hom 3 (diskSpec .P3).yPS = truncSerQToQ7 3 (TruncSerQ.lin 3 0) ∧
    toTruncSerQ7Hom 3 (diskSpec .P3).zPS = truncSerQToQ7 3 wQ_P3 := by
  have hz := toTruncSerQ7_implicitPS_eq (by omega : 0 < 3) (diskSpec .P3) wQ_P3
    (by simp [wQ_P3, diskSpec, DiskSpec.w0])
    (by simp only [diskSpec, map_zero, ZMod.val_zero, Nat.cast_zero]
        rw [truncSerQ3_eval_qfPoly]; simp [wQ_P3, TruncSerQ.lin, truncSerQ3_one_coeff]; norm_num)
    (by simp [diskSpec])
  refine ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW], ?_, hz⟩
  apply TruncSerQ7.ext; funext i; change ((PowerSeries.coeff i.1 (PowerSeries.C (0 : ℤ_[7]) + PowerSeries.X) : ℤ_[7]) : ℚ_[7]) = _
  rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  fin_cases i <;> simp [truncSerQToQ7, TruncSerQ.lin]

private lemma coeff_one_zPS_P5 :
    (9 : ℤ_[7]) * PowerSeries.coeff 1 (diskSpec .P5).zPS = -2 := by
  have hQ := congrArg (PowerSeries.coeff 1) (diskSpec .P5).qfPoly_PS
  have hx : (diskSpec .P5).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
  have hy : (diskSpec .P5).yPS = PowerSeries.C (-1 : ℤ_[7]) + PowerSeries.X := by
    simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
  have hz0 : PowerSeries.coeff 0 (diskSpec .P5).zPS = 1 := (diskSpec .P5).coeff0_coords.2.2
  rw [hx, hy, map_zero] at hQ
  have hc0 : PowerSeries.coeff 0 (PowerSeries.C (-1 : ℤ_[7]) + PowerSeries.X) = -1 := by simp
  have hc1 : PowerSeries.coeff 1 (PowerSeries.C (-1 : ℤ_[7]) + PowerSeries.X) = 1 := by simp
  have hmul : ∀ f g : PowerSeries ℤ_[7], PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := fun f g => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp
  have h0mul : ∀ f g : PowerSeries ℤ_[7], PowerSeries.coeff 0 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := fun f g => by
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have h0pow : ∀ (f : PowerSeries ℤ_[7]) (n : ℕ), PowerSeries.coeff 0 (f ^ n) = (PowerSeries.coeff 0 f) ^ n := fun f n => by
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have hpow2 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (f ^ 2) = 2 * PowerSeries.coeff 0 f * PowerSeries.coeff 1 f := fun f => by
    rw [sq, hmul]; ring
  have hpow3 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (f ^ 3) = 3 * PowerSeries.coeff 0 f ^ 2 * PowerSeries.coeff 1 f := fun f => by
    rw [pow_succ, hmul, h0pow, hpow2]; ring
  have hpow4 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (f ^ 4) = 4 * PowerSeries.coeff 0 f ^ 3 * PowerSeries.coeff 1 f := fun f => by
    rw [pow_succ, hmul, h0pow, hpow3]; ring
  have hnat0 : ∀ n : ℕ, PowerSeries.coeff 0 (n : PowerSeries ℤ_[7]) = n := fun n => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_natCast]
  have hnat1 : ∀ n : ℕ, PowerSeries.coeff 1 (n : PowerSeries ℤ_[7]) = 0 := fun n => by
    rw [← map_natCast (PowerSeries.C (R := ℤ_[7])), PowerSeries.coeff_C]; simp
  have h1_0 : PowerSeries.coeff 0 (1 : PowerSeries ℤ_[7]) = 1 := by simp
  have h1_1 : PowerSeries.coeff 1 (1 : PowerSeries ℤ_[7]) = 0 := by simp
  have h2_0 : PowerSeries.coeff 0 (2 : PowerSeries ℤ_[7]) = 2 := hnat0 2
  have h2_1 : PowerSeries.coeff 1 (2 : PowerSeries ℤ_[7]) = 0 := hnat1 2
  have h3_0 : PowerSeries.coeff 0 (3 : PowerSeries ℤ_[7]) = 3 := hnat0 3
  have h3_1 : PowerSeries.coeff 1 (3 : PowerSeries ℤ_[7]) = 0 := hnat1 3
  unfold qfPoly at hQ
  simp only [one_pow, one_mul, map_add, map_sub, hmul, h0mul, hpow2, hpow3, hpow4,
    h0pow, hc0, hc1, hz0, h1_0, h1_1, h2_0, h2_1, h3_0, h3_1] at hQ
  linear_combination hQ

lemma pt_le_divHom_k1 (B : Disk11) (xB yB zB : ℚ)
    (hB : ((diskSpec B).x0 : ℚ_[7]) = (xB : ℚ_[7]) ∧ ((diskSpec B).y0 : ℚ_[7]) = (yB : ℚ_[7]) ∧
          ((diskSpec B).z0 : ℚ_[7]) = (zB : ℚ_[7]))
    (f : Stage2.V 3 ℤ)
    (hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (h0 : Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom ℚ) f) xB yB zB = 0) :
    (1 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt B 0)) 1 ≤
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ := by
  refine pt_smul_le_divHom_of_ps_van 3 1 B 0 _ hfQ fun j hj => ?_
  have hj0 : j = 0 := by omega
  subst hj0
  rw [shiftPS_zero, evalV_PS, PowerSeries.coeff_zero_eq_constantCoeff, Stage2.mapV_evalV,
    ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.1,
    (diskSpec B).coeff0_coords.2.1, (diskSpec B).coeff0_coords.2.2]
  have hmc : Stage2.mapV 3 PowerSeries.constantCoeff
      (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) =
      Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f := by ext e; simp [Stage2.mapV]
  rw [hmc]
  apply PadicInt.coe_eq_zero.mp
  have h1 := congrArg (algebraMap ℚ ℚ_[7]) h0
  rw [Stage2.mapV_evalV, map_zero] at h1
  have h2 : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) =
      Stage2.mapV 3 (algebraMap ℚ ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) f) := by
    ext e; simp [Stage2.mapV]
  have hx : (algebraMap ℤ_[7] ℚ_[7]) (diskSpec B).x0 = (algebraMap ℚ ℚ_[7]) xB := hB.1
  have hy : (algebraMap ℤ_[7] ℚ_[7]) (diskSpec B).y0 = (algebraMap ℚ ℚ_[7]) yB := hB.2.1
  have hz : (algebraMap ℤ_[7] ℚ_[7]) (diskSpec B).z0 = (algebraMap ℚ ℚ_[7]) zB := hB.2.2
  have h3 := Stage2.mapV_evalV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)
    (diskSpec B).x0 (diskSpec B).y0 (diskSpec B).z0
  exact h3.trans (by rw [h2, hx, hy, hz]; exact h1)

lemma pt_le_divHom_trunc3 (B : Disk11) (k : ℕ) (hk : k ≤ 3) (xQ yQ zQ : TruncSerQ 3)
    (hB : toTruncSerQ7Hom 3 (diskSpec B).xPS = truncSerQToQ7 3 xQ ∧
          toTruncSerQ7Hom 3 (diskSpec B).yPS = truncSerQToQ7 3 yQ ∧
          toTruncSerQ7Hom 3 (diskSpec B).zPS = truncSerQToQ7 3 zQ)
    (f : Stage2.V 3 ℤ)
    (hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (hvan : ∀ j : Fin 3, j.1 < k →
      (Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom (TruncSerQ 3)) f) xQ yQ zQ).coeff j = 0) :
    (k : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt B 0)) 1 ≤
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ := by
  refine pt_smul_le_divHom_of_ps_van 3 k B 0 _ hfQ fun j hj => ?_
  rw [shiftPS_zero]
  apply PadicInt.coe_eq_zero.mp
  change (toTruncSerQ7Hom 3 (evalV_PS 3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) B)).coeff ⟨j, by omega⟩ = 0
  have heq : toTruncSerQ7Hom 3 (evalV_PS 3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) B) =
      truncSerQToQ7 3 (Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom (TruncSerQ 3)) f) xQ yQ zQ) := by
    rw [evalV_PS, Stage2.mapV_evalV, Stage2.mapV_evalV, hB.1, hB.2.1, hB.2.2]
    congr 1; funext e; simp only [Stage2.mapV, eq_intCast]
    change toTruncSerQ7Hom 3 ((PowerSeries.C (R := ℤ_[7])) ((f e : ℤ) : ℤ_[7])) = _
    rw [map_intCast (PowerSeries.C (R := ℤ_[7])) (f e), map_intCast, map_intCast]
  rw [heq]; change ((_ : ℚ) : ℚ_[7]) = 0; rw [hvan ⟨j, by omega⟩ hj, Rat.cast_zero]

lemma pt_le_divHom_P5_k2 (f : Stage2.V 3 ℤ)
    (hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (hvan : Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom (TruncSerQ 2)) f)
      1 (TruncSerQ.lin 2 (-1)) ⟨![1, (-2 : ℚ) / 9]⟩ = 0) :
    (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 ≤
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ := by
  have hzQ : toTruncSerQ7Hom 2 (diskSpec .P5).zPS = truncSerQToQ7 2 ⟨![1, (-2 : ℚ) / 9]⟩ := by
    apply TruncSerQ7.ext; funext i; fin_cases i
    · change ((PowerSeries.coeff 0 (diskSpec .P5).zPS : ℤ_[7]) : ℚ_[7]) = 1
      rw [(diskSpec .P5).coeff0_coords.2.2]; simp [diskSpec]
    · simp only [toTruncSerQ7Hom, truncSerQToQ7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      have h9 := congrArg (algebraMap ℤ_[7] ℚ_[7]) coeff_one_zPS_P5
      simp only [map_mul, map_ofNat, map_neg] at h9
      have h9ne : (9 : ℚ_[7]) ≠ 0 := by norm_num
      have hr : ((![1, (-2 : ℚ) / 9] ⟨1, by omega⟩ : ℚ) : ℚ_[7]) = -2 / 9 := by
        change (((-2 : ℚ) / 9 : ℚ) : ℚ_[7]) = -2 / 9; norm_num
      rw [hr]; field_simp [h9ne]; linear_combination h9
  have hxQ : toTruncSerQ7Hom 2 (diskSpec .P5).xPS = truncSerQToQ7 2 1 := by
    simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
  have hyQ : toTruncSerQ7Hom 2 (diskSpec .P5).yPS = truncSerQToQ7 2 (TruncSerQ.lin 2 (-1)) := by
    apply TruncSerQ7.ext; funext i; change ((PowerSeries.coeff i.1 (PowerSeries.C (-1 : ℤ_[7]) + PowerSeries.X) : ℤ_[7]) : ℚ_[7]) = _
    rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
    fin_cases i <;> simp [truncSerQToQ7, TruncSerQ.lin]
  refine pt_smul_le_divHom_of_ps_van 3 2 .P5 0 _ hfQ fun j hj => ?_
  rw [shiftPS_zero]
  apply PadicInt.coe_eq_zero.mp
  change (toTruncSerQ7Hom 2 (evalV_PS 3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) .P5)).coeff ⟨j, hj⟩ = 0
  have heq : toTruncSerQ7Hom 2 (evalV_PS 3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) .P5) =
      truncSerQToQ7 2 (Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom (TruncSerQ 2)) f)
        1 (TruncSerQ.lin 2 (-1)) ⟨![1, (-2 : ℚ) / 9]⟩) := by
    rw [evalV_PS, Stage2.mapV_evalV, Stage2.mapV_evalV, hxQ, hyQ, hzQ]
    congr 1; funext e; simp only [Stage2.mapV, eq_intCast]
    change toTruncSerQ7Hom 2 ((PowerSeries.C (R := ℤ_[7])) ((f e : ℤ) : ℤ_[7])) = _
    rw [map_intCast (PowerSeries.C (R := ℤ_[7])) (f e), map_intCast, map_intCast]
  rw [heq, hvan, map_zero]; rfl

lemma rat_coords_P1 : ((diskSpec .P1).x0 : ℚ_[7]) = (0 : ℚ) ∧ ((diskSpec .P1).y0 : ℚ_[7]) = (1 : ℚ) ∧ ((diskSpec .P1).z0 : ℚ_[7]) = (0 : ℚ) := by simp [diskSpec]
lemma rat_coords_P4 : ((diskSpec .P4).x0 : ℚ_[7]) = (1 : ℚ) ∧ ((diskSpec .P4).y0 : ℚ_[7]) = (1 : ℚ) ∧ ((diskSpec .P4).z0 : ℚ_[7]) = (1 : ℚ) := by simp [diskSpec]
lemma rat_coords_P5 : ((diskSpec .P5).x0 : ℚ_[7]) = (1 : ℚ) ∧ ((diskSpec .P5).y0 : ℚ_[7]) = ((-1 : ℚ) : ℚ_[7]) ∧ ((diskSpec .P5).z0 : ℚ_[7]) = (1 : ℚ) := by simp [diskSpec]
lemma rat_coords_P6 : ((diskSpec .P6).x0 : ℚ_[7]) = (1 : ℚ) ∧ ((diskSpec .P6).y0 : ℚ_[7]) = (((3 : ℚ) / 5 : ℚ) : ℚ_[7]) ∧ ((diskSpec .P6).z0 : ℚ_[7]) = (((2 : ℚ) / 5 : ℚ) : ℚ_[7]) := by
  have h5 : (5 : ℚ_[7]) ≠ 0 := by norm_num
  have hc5 : ((5 : ℤ_[7]) : ℚ_[7]) = 5 := map_ofNat (algebraMap ℤ_[7] ℚ_[7]) 5
  have hc3 : ((3 : ℤ_[7]) : ℚ_[7]) = 3 := map_ofNat (algebraMap ℤ_[7] ℚ_[7]) 3
  have hc2 : ((2 : ℤ_[7]) : ℚ_[7]) = 2 := map_ofNat (algebraMap ℤ_[7] ℚ_[7]) 2
  have hi : (inv5Z7 : ℚ_[7]) * 5 = 1 := by
    have h := congrArg (algebraMap ℤ_[7] ℚ_[7]) five_mul_inv5Z7
    rw [map_mul, map_one] at h
    change ((5 : ℤ_[7]) : ℚ_[7]) * (inv5Z7 : ℚ_[7]) = 1 at h
    rw [hc5] at h; linear_combination h
  refine ⟨by simp [diskSpec], ?_, ?_⟩
  · simp only [diskSpec, PadicInt.coe_mul, hc3, Rat.cast_div, Rat.cast_ofNat]; field_simp [h5]; linear_combination hi
  · simp only [diskSpec, PadicInt.coe_mul, hc2, Rat.cast_div, Rat.cast_ofNat]; field_simp [h5]; linear_combination hi

/-! ### Ultra-Fast Pure-Integer Fixed-Point Vanishing Certifiers (`P1`–`P6`) -/

def m3 (i j l : ℕ) (h : i + j + l = 3 ∧ ¬(3 ≤ i ∧ 1 ≤ l)) : Stage2.ReducedMon 3 :=
  ⟨(i, j, l), h.1, h.2⟩

private lemma evalV3_expand {R : Type*} [CommRing R] (f : Stage2.V 3 R) (x y z : R) :
    Stage2.evalV 3 f x y z =
      f (m3 3 0 0 ⟨rfl, by decide⟩) * x ^ 3 +
      f (m3 2 1 0 ⟨rfl, by decide⟩) * x ^ 2 * y +
      f (m3 2 0 1 ⟨rfl, by decide⟩) * x ^ 2 * z +
      f (m3 1 2 0 ⟨rfl, by decide⟩) * x * y ^ 2 +
      f (m3 1 1 1 ⟨rfl, by decide⟩) * x * y * z +
      f (m3 1 0 2 ⟨rfl, by decide⟩) * x * z ^ 2 +
      f (m3 0 3 0 ⟨rfl, by decide⟩) * y ^ 3 +
      f (m3 0 2 1 ⟨rfl, by decide⟩) * y ^ 2 * z +
      f (m3 0 1 2 ⟨rfl, by decide⟩) * y * z ^ 2 +
      f (m3 0 0 3 ⟨rfl, by decide⟩) * z ^ 3 := by
  have hlist : (Finset.univ : Finset (Stage2.ReducedMon 3)).val =
      Multiset.ofList [m3 3 0 0 ⟨rfl, by decide⟩, m3 2 1 0 ⟨rfl, by decide⟩, m3 2 0 1 ⟨rfl, by decide⟩,
       m3 1 2 0 ⟨rfl, by decide⟩, m3 1 1 1 ⟨rfl, by decide⟩, m3 1 0 2 ⟨rfl, by decide⟩,
       m3 0 3 0 ⟨rfl, by decide⟩, m3 0 2 1 ⟨rfl, by decide⟩, m3 0 1 2 ⟨rfl, by decide⟩,
       m3 0 0 3 ⟨rfl, by decide⟩] := by decide
  unfold Stage2.evalV Finset.sum
  rw [hlist]; simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.sum_coe,
    List.sum_cons, List.sum_nil, m3]; ring

private lemma evalV3_homog {R : Type*} [CommRing R] (f : Stage2.V 3 R) (s x y z : R) :
    Stage2.evalV 3 f (s * x) (s * y) (s * z) = s ^ 3 * Stage2.evalV 3 f x y z := by
  rw [evalV3_expand, evalV3_expand]; ring

lemma pt_le_divHom_k1_int (B : Disk11) (xZ yZ zZ : ℤ) (den : ℚ)
    (hB : ((diskSpec B).x0 : ℚ_[7]) = (((xZ : ℚ) / den : ℚ) : ℚ_[7]) ∧
          ((diskSpec B).y0 : ℚ_[7]) = (((yZ : ℚ) / den : ℚ) : ℚ_[7]) ∧
          ((diskSpec B).z0 : ℚ_[7]) = (((zZ : ℚ) / den : ℚ) : ℚ_[7]))
    (f : Stage2.V 3 ℤ)
    (hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (h0 : Stage2.evalV 3 f xZ yZ zZ = 0) :
    (1 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt B 0)) 1 ≤
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ := by
  refine pt_le_divHom_k1 B ((xZ : ℚ) / den) ((yZ : ℚ) / den) ((zZ : ℚ) / den) hB f hfQ ?_
  have hq : Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom ℚ) f) (xZ : ℚ) (yZ : ℚ) (zZ : ℚ) = 0 := by
    have h := congrArg (Int.castRingHom ℚ) h0
    rw [Stage2.mapV_evalV, map_zero] at h; exact h
  have hsc : Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom ℚ) f) (den⁻¹ * xZ) (den⁻¹ * yZ) (den⁻¹ * zZ) = 0 := by
    rw [evalV3_homog, hq, mul_zero]
  simpa only [div_eq_inv_mul] using hsc

private lemma truncSerQ3_int_coeff (n : ℤ) :
    ((Int.castRingHom (TruncSerQ 3)) n).coeff 0 = (n : ℚ) ∧
    ((Int.castRingHom (TruncSerQ 3)) n).coeff 1 = 0 ∧
    ((Int.castRingHom (TruncSerQ 3)) n).coeff 2 = 0 := by
  have h0 : ∀ m : ℤ, ((m : TruncSerQ 3)).coeff 0 = (m : ℚ) ∧
      ((m : TruncSerQ 3)).coeff 1 = 0 ∧ ((m : TruncSerQ 3)).coeff 2 = 0 := fun m => by
    induction m using Int.induction_on with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
      have ha : ∀ (a b : TruncSerQ 3) (i : Fin 3), (a + b).coeff i = a.coeff i + b.coeff i := fun _ _ _ => rfl
      rw [Int.cast_add, Int.cast_one, Int.cast_add, Int.cast_one, ha, ha, ha, ih.1, ih.2.1, ih.2.2,
        truncSerQ3_one_coeff.1, truncSerQ3_one_coeff.2.1, truncSerQ3_one_coeff.2.2]
      exact ⟨rfl, add_zero 0, add_zero 0⟩
    | pred k ih =>
      have hs : ∀ (a b : TruncSerQ 3) (i : Fin 3), (a - b).coeff i = a.coeff i - b.coeff i :=
        fun a b i => (sub_eq_add_neg (a.coeff i) (b.coeff i)).symm
      rw [Int.cast_sub, Int.cast_one, Int.cast_sub, Int.cast_one, hs, hs, hs, ih.1, ih.2.1, ih.2.2,
        truncSerQ3_one_coeff.1, truncSerQ3_one_coeff.2.1, truncSerQ3_one_coeff.2.2]
      exact ⟨rfl, sub_zero 0, sub_zero 0⟩
  exact h0 n

private lemma truncSerQ2_int_coeff (n : ℤ) :
    ((Int.castRingHom (TruncSerQ 2)) n).coeff 0 = (n : ℚ) ∧
    ((Int.castRingHom (TruncSerQ 2)) n).coeff 1 = 0 := by
  have h1 : (1 : TruncSerQ 2).coeff 0 = 1 ∧ (1 : TruncSerQ 2).coeff 1 = 0 := ⟨rfl, rfl⟩
  have h0 : ∀ m : ℤ, ((m : TruncSerQ 2)).coeff 0 = (m : ℚ) ∧ ((m : TruncSerQ 2)).coeff 1 = 0 := fun m => by
    induction m using Int.induction_on with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have ha : ∀ (a b : TruncSerQ 2) (i : Fin 2), (a + b).coeff i = a.coeff i + b.coeff i := fun _ _ _ => rfl
      rw [Int.cast_add, Int.cast_one, Int.cast_add, Int.cast_one, ha, ha, ih.1, ih.2, h1.1, h1.2]
      exact ⟨rfl, add_zero 0⟩
    | pred k ih =>
      have hs : ∀ (a b : TruncSerQ 2) (i : Fin 2), (a - b).coeff i = a.coeff i - b.coeff i :=
        fun a b i => (sub_eq_add_neg (a.coeff i) (b.coeff i)).symm
      rw [Int.cast_sub, Int.cast_one, Int.cast_sub, Int.cast_one, hs, hs, ih.1, ih.2, h1.1, h1.2]
      exact ⟨rfl, sub_zero 0⟩
  exact h0 n

private lemma truncSerQ2_mul_coeff (a b : TruncSerQ 2) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 ∧
    (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 := by
  refine ⟨?_, ?_⟩
  · change (TruncSerQ.prod a b).coeff 0 = _; simp [TruncSerQ.prod]
  · change (TruncSerQ.prod a b).coeff 1 = _; simp [TruncSerQ.prod, Fin.sum_univ_succ]

private lemma evalV3_trunc3_coeffs (f : Stage2.V 3 ℤ) (x y z : TruncSerQ 3)
    (x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℚ)
    (hx : x.coeff 0 = x0 ∧ x.coeff 1 = x1 ∧ x.coeff 2 = x2)
    (hy : y.coeff 0 = y0 ∧ y.coeff 1 = y1 ∧ y.coeff 2 = y2)
    (hz : z.coeff 0 = z0 ∧ z.coeff 1 = z1 ∧ z.coeff 2 = z2) :
    let E := Stage2.evalV 3 (Stage2.mapV 3 (Int.castRingHom (TruncSerQ 3)) f) x y z
    let c0 : ℚ := f (m3 3 0 0 ⟨rfl, by decide⟩); let c1 : ℚ := f (m3 2 1 0 ⟨rfl, by decide⟩)
    let c2 : ℚ := f (m3 2 0 1 ⟨rfl, by decide⟩); let c3 : ℚ := f (m3 1 2 0 ⟨rfl, by decide⟩)
    let c4 : ℚ := f (m3 1 1 1 ⟨rfl, by decide⟩); let c5 : ℚ := f (m3 1 0 2 ⟨rfl, by decide⟩)
    let c6 : ℚ := f (m3 0 3 0 ⟨rfl, by decide⟩); let c7 : ℚ := f (m3 0 2 1 ⟨rfl, by decide⟩)
    let c8 : ℚ := f (m3 0 1 2 ⟨rfl, by decide⟩); let c9 : ℚ := f (m3 0 0 3 ⟨rfl, by decide⟩)
    E.coeff 0 = c0 * x0 ^ 3 + c1 * x0 ^ 2 * y0 + c2 * x0 ^ 2 * z0 + c3 * x0 * y0 ^ 2 +
      c4 * x0 * y0 * z0 + c5 * x0 * z0 ^ 2 + c6 * y0 ^ 3 + c7 * y0 ^ 2 * z0 + c8 * y0 * z0 ^ 2 + c9 * z0 ^ 3 ∧
    E.coeff 1 = c0 * (3 * x0 ^ 2 * x1) + c1 * (2 * x0 * x1 * y0 + x0 ^ 2 * y1) +
      c2 * (2 * x0 * x1 * z0 + x0 ^ 2 * z1) + c3 * (x1 * y0 ^ 2 + 2 * x0 * y0 * y1) +
      c4 * (x1 * y0 * z0 + x0 * y1 * z0 + x0 * y0 * z1) + c5 * (x1 * z0 ^ 2 + 2 * x0 * z0 * z1) +
      c6 * (3 * y0 ^ 2 * y1) + c7 * (2 * y0 * y1 * z0 + y0 ^ 2 * z1) +
      c8 * (y1 * z0 ^ 2 + 2 * y0 * z0 * z1) + c9 * (3 * z0 ^ 2 * z1) ∧
    E.coeff 2 = c0 * (3 * x0 ^ 2 * x2 + 3 * x0 * x1 ^ 2) +
      c1 * ((2 * x0 * x2 + x1 ^ 2) * y0 + 2 * x0 * x1 * y1 + x0 ^ 2 * y2) +
      c2 * ((2 * x0 * x2 + x1 ^ 2) * z0 + 2 * x0 * x1 * z1 + x0 ^ 2 * z2) +
      c3 * (x2 * y0 ^ 2 + 2 * x1 * y0 * y1 + x0 * (2 * y0 * y2 + y1 ^ 2)) +
      c4 * (x2 * y0 * z0 + x1 * (y1 * z0 + y0 * z1) + x0 * (y2 * z0 + y1 * z1 + y0 * z2)) +
      c5 * (x2 * z0 ^ 2 + 2 * x1 * z0 * z1 + x0 * (2 * z0 * z2 + z1 ^ 2)) +
      c6 * (3 * y0 ^ 2 * y2 + 3 * y0 * y1 ^ 2) +
      c7 * ((2 * y0 * y2 + y1 ^ 2) * z0 + 2 * y0 * y1 * z1 + y0 ^ 2 * z2) +
      c8 * (y2 * z0 ^ 2 + 2 * y1 * z0 * z1 + y0 * (2 * z0 * z2 + z1 ^ 2)) +
      c9 * (3 * z0 ^ 2 * z2 + 3 * z0 * z1 ^ 2) := by
  have ha : ∀ (a b : TruncSerQ 3) (i : Fin 3), (a + b).coeff i = a.coeff i + b.coeff i := fun _ _ _ => rfl
  have hm := truncSerQ3_mul_coeff
  have hp2 : ∀ a : TruncSerQ 3, (a ^ 2).coeff 0 = a.coeff 0 ^ 2 ∧ (a ^ 2).coeff 1 = 2 * a.coeff 0 * a.coeff 1 ∧
      (a ^ 2).coeff 2 = 2 * a.coeff 0 * a.coeff 2 + a.coeff 1 ^ 2 := fun a => by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [sq]; simp only [(hm a a).1, (hm a a).2.1, (hm a a).2.2]; ring)
  have hp3 : ∀ a : TruncSerQ 3, (a ^ 3).coeff 0 = a.coeff 0 ^ 3 ∧ (a ^ 3).coeff 1 = 3 * a.coeff 0 ^ 2 * a.coeff 1 ∧
      (a ^ 3).coeff 2 = 3 * a.coeff 0 ^ 2 * a.coeff 2 + 3 * a.coeff 0 * a.coeff 1 ^ 2 := fun a => by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [pow_succ]; simp only [(hm _ _).1, (hm _ _).2.1, (hm _ _).2.2, (hp2 a).1, (hp2 a).2.1, (hp2 a).2.2]; ring
  dsimp only; rw [evalV3_expand]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ha, (hm _ _).1, (hp2 _).1, (hp3 _).1, Stage2.mapV, (truncSerQ3_int_coeff _).1, hx.1, hy.1, hz.1]
  · simp only [ha, (hm _ _).1, (hm _ _).2.1, (hp2 _).1, (hp2 _).2.1, (hp3 _).1, (hp3 _).2.1,
      Stage2.mapV, (truncSerQ3_int_coeff _).1, (truncSerQ3_int_coeff _).2.1, hx.1, hx.2.1, hy.1, hy.2.1, hz.1, hz.2.1]; ring
  · simp only [ha, (hm _ _).1, (hm _ _).2.1, (hm _ _).2.2, (hp2 _).1, (hp2 _).2.1, (hp2 _).2.2,
      (hp3 _).1, (hp3 _).2.1, (hp3 _).2.2, Stage2.mapV, (truncSerQ3_int_coeff _).1,
      (truncSerQ3_int_coeff _).2.1, (truncSerQ3_int_coeff _).2.2, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2, hz.1, hz.2.1, hz.2.2]; ring

lemma pt_le_divHom_P1_k (k : ℕ) (hk : k ≤ 3) (f : Stage2.V 3 ℤ)
    (hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (h0 : 0 < k → f (m3 0 3 0 ⟨rfl, by decide⟩) = 0)
    (h1 : 1 < k → f (m3 0 2 1 ⟨rfl, by decide⟩) = 0)
    (h2 : 2 < k → f (m3 0 1 2 ⟨rfl, by decide⟩) - f (m3 1 2 0 ⟨rfl, by decide⟩) = 0) :
    (k : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 ≤
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ := by
  have he := evalV3_trunc3_coeffs f wQ_P1 1 (TruncSerQ.lin 3 0) 0 0 (-1) 1 0 0 0 1 0
    ⟨rfl, rfl, rfl⟩ truncSerQ3_one_coeff ⟨rfl, rfl, rfl⟩
  refine pt_le_divHom_trunc3 .P1 k hk wQ_P1 1 (TruncSerQ.lin 3 0) toTruncSerQ7_P1 f hfQ fun j hj => ?_
  fin_cases j
  · rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, he.1]
    have hc := congrArg (Int.cast (R := ℚ)) (h0 hj); push_cast at hc; linear_combination hc
  · rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, he.2.1]
    have hc := congrArg (Int.cast (R := ℚ)) (h1 hj); push_cast at hc; linear_combination hc
  · rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, he.2.2]
    have hc := congrArg (Int.cast (R := ℚ)) (h2 hj); push_cast at hc; linear_combination hc

lemma pt_le_divHom_P2_k (k : ℕ) (hk : k ≤ 3) (f : Stage2.V 3 ℤ)
    (hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (h0 : 0 < k → f (m3 3 0 0 ⟨rfl, by decide⟩) + f (m3 2 1 0 ⟨rfl, by decide⟩) +
        f (m3 1 2 0 ⟨rfl, by decide⟩) + f (m3 0 3 0 ⟨rfl, by decide⟩) = 0)
    (h1 : 1 < k → f (m3 2 1 0 ⟨rfl, by decide⟩) - f (m3 2 0 1 ⟨rfl, by decide⟩) +
        2 * f (m3 1 2 0 ⟨rfl, by decide⟩) - f (m3 1 1 1 ⟨rfl, by decide⟩) +
        3 * f (m3 0 3 0 ⟨rfl, by decide⟩) - f (m3 0 2 1 ⟨rfl, by decide⟩) = 0)
    (h2 : 2 < k → -2 * f (m3 2 0 1 ⟨rfl, by decide⟩) + f (m3 1 2 0 ⟨rfl, by decide⟩) -
        3 * f (m3 1 1 1 ⟨rfl, by decide⟩) + f (m3 1 0 2 ⟨rfl, by decide⟩) +
        3 * f (m3 0 3 0 ⟨rfl, by decide⟩) - 4 * f (m3 0 2 1 ⟨rfl, by decide⟩) +
        f (m3 0 1 2 ⟨rfl, by decide⟩) = 0) :
    (k : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 ≤
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ := by
  have he := evalV3_trunc3_coeffs f 1 (TruncSerQ.lin 3 1) wQ_P2 1 0 0 1 1 0 0 (-1) (-2)
    truncSerQ3_one_coeff ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  refine pt_le_divHom_trunc3 .P2 k hk 1 (TruncSerQ.lin 3 1) wQ_P2 toTruncSerQ7_P2 f hfQ fun j hj => ?_
  fin_cases j
  · rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, he.1]
    have hc := congrArg (Int.cast (R := ℚ)) (h0 hj); push_cast at hc; linear_combination hc
  · rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, he.2.1]
    have hc := congrArg (Int.cast (R := ℚ)) (h1 hj); push_cast at hc; linear_combination hc
  · rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, he.2.2]
    have hc := congrArg (Int.cast (R := ℚ)) (h2 hj); push_cast at hc; linear_combination hc

lemma pt_le_divHom_P3_k (k : ℕ) (hk : k ≤ 3) (f : Stage2.V 3 ℤ)
    (hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (h0 : 0 < k → f (m3 3 0 0 ⟨rfl, by decide⟩) + f (m3 2 0 1 ⟨rfl, by decide⟩) +
        f (m3 1 0 2 ⟨rfl, by decide⟩) + f (m3 0 0 3 ⟨rfl, by decide⟩) = 0)
    (h1 : 1 < k → 2 * f (m3 2 1 0 ⟨rfl, by decide⟩) + f (m3 2 0 1 ⟨rfl, by decide⟩) +
        2 * f (m3 1 1 1 ⟨rfl, by decide⟩) + 2 * f (m3 1 0 2 ⟨rfl, by decide⟩) +
        2 * f (m3 0 1 2 ⟨rfl, by decide⟩) + 3 * f (m3 0 0 3 ⟨rfl, by decide⟩) = 0)
    (h2 : 2 < k → 2 * f (m3 2 0 1 ⟨rfl, by decide⟩) + 4 * f (m3 1 2 0 ⟨rfl, by decide⟩) +
        2 * f (m3 1 1 1 ⟨rfl, by decide⟩) + 5 * f (m3 1 0 2 ⟨rfl, by decide⟩) +
        4 * f (m3 0 2 1 ⟨rfl, by decide⟩) + 4 * f (m3 0 1 2 ⟨rfl, by decide⟩) +
        9 * f (m3 0 0 3 ⟨rfl, by decide⟩) = 0) :
    (k : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 ≤
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ := by
  have he := evalV3_trunc3_coeffs f 1 (TruncSerQ.lin 3 0) wQ_P3 1 0 0 0 1 0 1 (1 / 2) (1 / 2)
    truncSerQ3_one_coeff ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  refine pt_le_divHom_trunc3 .P3 k hk 1 (TruncSerQ.lin 3 0) wQ_P3 toTruncSerQ7_P3 f hfQ fun j hj => ?_
  fin_cases j
  · rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, he.1]
    have hc := congrArg (Int.cast (R := ℚ)) (h0 hj); push_cast at hc; linear_combination hc
  · rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, he.2.1]
    have hc := congrArg (Int.cast (R := ℚ)) (h1 hj); push_cast at hc; linear_combination (1 / 2 : ℚ) * hc
  · rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, he.2.2]
    have hc := congrArg (Int.cast (R := ℚ)) (h2 hj); push_cast at hc; linear_combination (1 / 4 : ℚ) * hc

lemma pt_le_divHom_P5_k2_int (f : Stage2.V 3 ℤ)
    (hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (h0 : f (m3 3 0 0 ⟨rfl, by decide⟩) - f (m3 2 1 0 ⟨rfl, by decide⟩) + f (m3 2 0 1 ⟨rfl, by decide⟩) +
        f (m3 1 2 0 ⟨rfl, by decide⟩) - f (m3 1 1 1 ⟨rfl, by decide⟩) + f (m3 1 0 2 ⟨rfl, by decide⟩) -
        f (m3 0 3 0 ⟨rfl, by decide⟩) + f (m3 0 2 1 ⟨rfl, by decide⟩) - f (m3 0 1 2 ⟨rfl, by decide⟩) +
        f (m3 0 0 3 ⟨rfl, by decide⟩) = 0)
    (h1 : 9 * f (m3 2 1 0 ⟨rfl, by decide⟩) - 2 * f (m3 2 0 1 ⟨rfl, by decide⟩) -
        18 * f (m3 1 2 0 ⟨rfl, by decide⟩) + 11 * f (m3 1 1 1 ⟨rfl, by decide⟩) -
        4 * f (m3 1 0 2 ⟨rfl, by decide⟩) + 27 * f (m3 0 3 0 ⟨rfl, by decide⟩) -
        20 * f (m3 0 2 1 ⟨rfl, by decide⟩) + 13 * f (m3 0 1 2 ⟨rfl, by decide⟩) -
        6 * f (m3 0 0 3 ⟨rfl, by decide⟩) = 0) :
    (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 ≤
      Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ := by
  refine pt_le_divHom_P5_k2 f hfQ ?_
  apply TruncSerQ.ext; funext j
  rw [evalV3_expand]
  have ha : ∀ (a b : TruncSerQ 2) (i : Fin 2), (a + b).coeff i = a.coeff i + b.coeff i := fun _ _ _ => rfl
  have hm := truncSerQ2_mul_coeff
  have h1c : (1 : TruncSerQ 2).coeff 0 = 1 ∧ (1 : TruncSerQ 2).coeff 1 = 0 := ⟨rfl, rfl⟩
  have hyc : (TruncSerQ.lin 2 (-1)).coeff 0 = -1 ∧ (TruncSerQ.lin 2 (-1)).coeff 1 = 1 := ⟨rfl, rfl⟩
  have hp2 : ∀ a : TruncSerQ 2, (a ^ 2).coeff 0 = a.coeff 0 ^ 2 ∧ (a ^ 2).coeff 1 = 2 * a.coeff 0 * a.coeff 1 := fun a => by
    refine ⟨?_, ?_⟩ <;> (rw [sq]; simp only [(hm a a).1, (hm a a).2]; ring)
  have hp3 : ∀ a : TruncSerQ 2, (a ^ 3).coeff 0 = a.coeff 0 ^ 3 ∧ (a ^ 3).coeff 1 = 3 * a.coeff 0 ^ 2 * a.coeff 1 := fun a => by
    refine ⟨?_, ?_⟩ <;>
    · rw [pow_succ]; simp only [(hm _ _).1, (hm _ _).2, (hp2 a).1, (hp2 a).2]; ring
  fin_cases j
  · change _ = 0; rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl]
    simp only [ha, (hm _ _).1, (hp2 _).1, (hp3 _).1, Stage2.mapV, (truncSerQ2_int_coeff _).1,
      h1c.1, hyc.1, Matrix.cons_val_zero]
    have hc := congrArg (Int.cast (R := ℚ)) h0; push_cast at hc; linear_combination hc
  · change _ = 0; rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl]
    simp only [ha, (hm _ _).1, (hm _ _).2, (hp2 _).1, (hp2 _).2, (hp3 _).1, (hp3 _).2,
      Stage2.mapV, (truncSerQ2_int_coeff _).1, (truncSerQ2_int_coeff _).2, h1c.1, h1c.2, hyc.1, hyc.2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc := congrArg (Int.cast (R := ℚ)) h1; push_cast at hc; linear_combination (1 / 9 : ℚ) * hc

/-- Integer-scaled golden-line verifier (`mulV 3 1 (den • f) (goldAuxLineZ l) = mulV 1 3 (goldLineZ l) qZ`),
giving ultra-fast integer `decide +kernel` checks for `RLineF` membership! -/
def goldAuxLineZ (l : Fin 4) : Stage2.V 1 ℤ :=
  match l with | 3 => Stage2.linFormV1 1 0 (-1) | _ => Stage2.linFormV1 0 0 1

lemma RLine_mul_eq_of_int (l : Fin 4) (f : Stage2.V 3 ℤ) (den : ℤ) (hden : den ≠ 0) (qZ : Stage2.V 3 ℤ)
    (hmul : Stage2.mulV 3 1 (den • f) (goldAuxLineZ l) = Stage2.mulV 1 3 (goldLineZ l) qZ) :
    ∃ q : Stage2.V 3 ℚ,
      Stage2.mulV 3 1 (Stage2.mapV 3 (Int.castRingHom ℚ) f) (goldAuxLine l) = Stage2.mulV 1 3 (goldLine l) q := by
  refine ⟨((den : ℚ)⁻¹) • Stage2.mapV 3 (Int.castRingHom ℚ) qZ, ?_⟩
  have hq := congrArg (Stage2.mapV 4 (Int.castRingHom ℚ)) hmul
  rw [Stage2.mapV_mulV 3 1, Stage2.mapV_mulV 1 3, Stage2.mapV_smul] at hq
  have haux : Stage2.mapV 1 (Int.castRingHom ℚ) (goldAuxLineZ l) = goldAuxLine l := by
    fin_cases l <;> (ext t; simp [goldAuxLineZ, goldAuxLine, Stage2.mapV, Stage2.linFormV1, Stage2.monToV])
  have hgl : Stage2.mapV 1 (Int.castRingHom ℚ) (goldLineZ l) = goldLine l := by
    ext t; simp [goldLine, Stage2.mapV]
  rw [haux, hgl] at hq
  have hsc := congrArg (((den : ℚ)⁻¹) • ·) hq
  rw [LinearMap.map_smul, LinearMap.smul_apply, smul_smul, eq_intCast, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hden), one_smul] at hsc
  rw [LinearMap.map_smul]
  exact hsc

lemma mem_homSpace_vac (rlines : List (Fin 4)) (hrl_len : rlines.length ≤ 1)
    (fix : List (Disk11 × ℤ)) (hfix_nd : (fix.map Prod.fst).Nodup)
    (f : Stage2.V 3 ℤ)
    (hrl : ∀ l ∈ rlines, ∃ q : Stage2.V 3 ℚ,
      Stage2.mulV 3 1 (Stage2.mapV 3 (Int.castRingHom ℚ) f) (goldAuxLine l) = Stage2.mulV 1 3 (goldLine l) q)
    (hfix : ∀ bk ∈ fix, ∀ hfQ : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ≠ 0,
      bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1 ≤
        Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ) :
    Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) ∈
      Stage2.homSpace 3 ((rlines.map (RLineF ℚ_[7])).sum +
        (fix.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum) := by
  intro hfQ pl
  have hf_map : Stage2.mapV 3 (algebraMap ℚ ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) f) =
      Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f) := by
    ext e; simp [Stage2.mapV]
  have hfQQ : Stage2.mapV 3 (algebraMap ℚ ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) f) ≠ 0 :=
    hf_map.symm ▸ hfQ
  have hrl_bound : (rlines.map (RLineF ℚ_[7])).sum pl ≤ Stage2.divHom 3 _ hfQ pl := by
    cases rlines with
    | nil => simp; exact Stage2.divHom_nonneg 3 _ hfQ pl
    | cons l t =>
      cases t with
      | nil =>
        rcases hrl l List.mem_cons_self with ⟨q, hq⟩
        have h1 := RLineQ7_le_divHom_of_mul_eq l (Stage2.mapV 3 (Int.castRingHom ℚ) f) q hfQQ hq pl
        have hdiv_eq : Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℚ ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℚ) f)) hfQQ =
            Stage2.divHom 3 (Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) f)) hfQ := by
          congr 1
        simpa [hdiv_eq] using h1
      | cons _ _ => simp at hrl_len
  have hfix_bound : ∀ L : List (Disk11 × ℤ), (L.map Prod.fst).Nodup →
      (∀ bk ∈ L, bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1 ≤ Stage2.divHom 3 _ hfQ) →
      (L.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum pl ≤
        Stage2.divHom 3 _ hfQ pl ∧
      ((∀ bk ∈ L, pl ≠ Stage2.ptPlace (diskParamPt bk.1 0)) →
        (L.map (fun bk => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum pl = 0) := by
    intro L hnd hle
    induction L with
    | nil => exact ⟨by simp; exact Stage2.divHom_nonneg 3 _ hfQ pl, fun _ => by simp⟩
    | cons bk t ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases ih hnd.2 (fun x hx => hle x (List.mem_cons_of_mem bk hx)) with ⟨ih_le, ih_zero⟩
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
      refine ⟨?_, fun hne => ?_⟩
      · by_cases hp : pl = Stage2.ptPlace (diskParamPt bk.1 0)
        · have ht0 : (t.map (fun x => x.2 • Finsupp.single (Stage2.ptPlace (diskParamPt x.1 0)) (1 : ℤ))).sum pl = 0 :=
            ih_zero fun x hx hpx => hnd.1 (List.mem_map.mpr ⟨x, hx, (ptPlace_diskParamPt_inj (hp.symm.trans hpx)).1.symm⟩)
          rw [ht0, add_zero]; exact hle bk List.mem_cons_self pl
        · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hp, smul_zero, zero_add]; exact ih_le
      · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (hne bk List.mem_cons_self), smul_zero, zero_add]
        exact ih_zero fun x hx => hne x (List.mem_cons_of_mem bk hx)
  rcases hfix_bound fix hfix_nd (fun bk hbk => hfix bk hbk hfQ) with ⟨hfl, hfz⟩
  rw [Finsupp.add_apply]
  by_cases hp : ∃ bk ∈ fix, pl = Stage2.ptPlace (diskParamPt bk.1 0)
  · rcases hp with ⟨bk, _, rfl⟩
    have hr0 : (rlines.map (RLineF ℚ_[7])).sum (Stage2.ptPlace (diskParamPt bk.1 0)) = 0 := by
      cases rlines with
      | nil => simp
      | cons l t =>
        cases t with
        | nil => simp [Finsupp.notMem_support_iff.mp (ptPlace_notMem_RLineQ7 bk.1 0 l)]
        | cons _ _ => simp at hrl_len
    rw [hr0, zero_add]; exact hfl
  · push Not at hp; rw [hfz hp, add_zero]; exact hrl_bound

/-! ## Section 4: Universal Hensel, Direct-Split, Moving-Cubic, & Disjointness Certifiers -/

lemma certify_hensel_root {d : ℕ} (F : Stage2.V d (PowerSeries ℤ_[7])) (F5 : Stage2.V d ModSer5)
    (hF5 : ∀ e, toModSer5 (F e) = F5 e) (R : Disk11) (m4 : ℕ) (s5 : ModSer5)
    (hs5_0 : s5.c0 = 0)
    (hg0 : mod5To7 (Stage2.evalV d (Stage2.mapV d modSer5ConstHom F5) (diskX5 R) (diskY5 R) (diskZ5 R)).c0 = 0)
    (hg1 : mod5To7 (Stage2.evalV d (Stage2.mapV d modSer5ConstHom F5) (diskX5 R) (diskY5 R) (diskZ5 R)).c1 ≠ 0)
    (hm4_ev : evalModSer5AtSevenMul (Stage2.evalV d (Stage2.mapV d modSer5ConstHom F5) (diskX5 R) (diskY5 R) (diskZ5 R))
      (m4 : ZMod (7 ^ 5)) = 0)
    (hvan5 : Stage2.evalV d F5 ((shiftModSer9To5 (coordsN9 R).1 m4).comp s5)
      ((shiftModSer9To5 (coordsN9 R).2.1 m4).comp s5) ((shiftModSer9To5 (coordsN9 R).2.2 m4).comp s5) = 0) :
    ∃ (m0 : ℤ_[7])
      (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0) (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
      (h1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) ≠ 0),
      PadicInt.toZModPow 4 m0 = (m4 : ZMod (7 ^ 4)) ∧
      toModSer5 (henselRootPSFrom d F R m0 h0 h1) = s5 ∧
      ∀ m : ℤ_[7],
        mod5To4 (PadicInt.toZModPow 5 (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m)
          (henselRootPSFromTilde d F R m0 h0 h1))) =
        mod5To4 (henselM5 m4 s5 (PadicInt.toZModPow 5 m)) := by
  have hg5 := toModSer5_evalV_PS_const F F5 hF5 R
  have hf0 : PadicInt.toZMod (PowerSeries.coeff 0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) = 0 := by
    rw [toZMod_coeff0_of_ms5 hg5]; exact hg0
  have hf1 : PadicInt.toZMod (PowerSeries.coeff 1 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R)) ≠ 0 := by
    rw [toZMod_coeff1_of_ms5 hg5]; exact hg1
  obtain ⟨m0, h0, hm4⟩ := exists_evalPS_eq_zero_and_mod4 _ hf0 hf1 m4 (by rw [hg5]; exact hm4_ev)
  have h1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) ≠ 0 := by
    have hsh := congrArg (PowerSeries.coeff 1) (toZMod_shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hsh; rwa [hsh]
  rcases toModSerN9_coords R with ⟨hx9, hy9, hz9⟩
  have hs5 := toModSer5_henselRootPSFrom_eq d F R m0 h0 h1 F5 hF5
    (shiftModSer9To5 (coordsN9 R).1 m4) (shiftModSer9To5 (coordsN9 R).2.1 m4) (shiftModSer9To5 (coordsN9 R).2.2 m4)
    (toModSer5_shiftPS_eq _ _ m0 m4 hx9 hm4) (toModSer5_shiftPS_eq _ _ m0 m4 hy9 hm4)
    (toModSer5_shiftPS_eq _ _ m0 m4 hz9 hm4) s5 hs5_0 hvan5
  exact ⟨m0, h0, h1, hm4, hs5, mod5To4_henselRoot_eq h0 h1 hm4 hs5⟩

lemma mod5To49_eq_henselM49 {mR : ℤ_[7]} {m4 : ℕ} {s5 : ModSer5} {m : ℤ_[7]}
    (h : mod5To4 (PadicInt.toZModPow 5 mR) = mod5To4 (henselM5 m4 s5 (PadicInt.toZModPow 5 m))) :
    mod5To49 (PadicInt.toZModPow 5 mR) = henselM49 m4 s5 (mod5To49 (PadicInt.toZModPow 5 m)) := by
  have h1 := congrArg mod4To49 h
  rwa [mod4To49_mod5To4, mod4To49_mod5To4, mod5To49_henselM5] at h1

lemma mod5To343_eq_henselM343 {mR : ℤ_[7]} {m4 : ℕ} {s5 : ModSer5} {m : ℤ_[7]}
    (h : mod5To4 (PadicInt.toZModPow 5 mR) = mod5To4 (henselM5 m4 s5 (PadicInt.toZModPow 5 m))) :
    mod5To343 (PadicInt.toZModPow 5 mR) = henselM343 m4 s5 (mod5To343 (PadicInt.toZModPow 5 m)) := by
  have h1 := congrArg mod4To343 h
  rwa [mod4To343_mod5To4, mod4To343_mod5To4, mod5To343_henselM5] at h1

private lemma map_t2DenW {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (t2DenW x y z) = t2DenW (φ x) (φ y) (φ z) := by
  simp only [t2DenW, map_add, map_sub, map_mul, map_pow, map_ofNat]
private lemma map_t2E1yw {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (t2E1yw x y z) = t2E1yw (φ x) (φ y) (φ z) := by
  simp only [t2E1yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
private lemma map_t2E1w {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (t2E1w x y z) = t2E1w (φ x) (φ y) (φ z) := by
  simp only [t2E1w, map_add, map_sub, map_mul, map_pow, map_ofNat]
private lemma map_t2E2yw {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (t2E2yw x y z) = t2E2yw (φ x) (φ y) (φ z) := by
  simp only [t2E2yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
private lemma map_t2E2w {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (t2E2w x y z) = t2E2w (φ x) (φ y) (φ z) := by
  simp only [t2E2w, map_add, map_sub, map_mul, map_pow, map_ofNat]
private lemma map_qcT2M11w {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (qcT2M11w x y z) = qcT2M11w (φ x) (φ y) (φ z) := by
  simp only [qcT2M11w, map_add, map_sub, map_mul, map_pow, map_ofNat]
private lemma map_t2E3yw {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (t2E3yw x y z) = t2E3yw (φ x) (φ y) (φ z) := by
  simp only [t2E3yw, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
private lemma map_qcT2M12w {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (qcT2M12w x y z) = qcT2M12w (φ x) (φ y) (φ z) := by
  simp only [qcT2M12w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
private lemma map_qcT2M21w {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (qcT2M21w x y z) = qcT2M21w (φ x) (φ y) (φ z) := by
  simp only [qcT2M21w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
private lemma map_t2E3w {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x y z : R) :
    φ (t2E3w x y z) = t2E3w (φ x) (φ y) (φ z) := by
  simp only [t2E3w, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

lemma map_qcT2ChowW {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b c x y z : R) :
    φ (qcT2ChowW a b c x y z) = qcT2ChowW (φ a) (φ b) (φ c) (φ x) (φ y) (φ z) := by
  simp only [qcT2ChowW, map_add, map_mul, map_pow, map_t2DenW, map_t2E1yw, map_t2E1w,
    map_t2E2yw, map_t2E2w, map_qcT2M11w, map_t2E3yw, map_qcT2M12w, map_qcT2M21w, map_t2E3w]

lemma map_qcT3ChowW {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b c x y z : R) :
    φ (qcT3ChowW a b c x y z) = qcT3ChowW (φ a) (φ b) (φ c) (φ x) (φ y) (φ z) := by
  have h5 : ∀ cs : Fin 18 → ℤ, φ (qcEvalDeg5 cs x y z) = qcEvalDeg5 cs (φ x) (φ y) (φ z) :=
    fun cs => map_qcEvalDeg5_fn φ (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _) cs x y z
  simp only [qcT3ChowW, map_add, map_mul, map_pow, h5]

lemma t2ChowW_ne_zero_of_mod7 (Q : Disk11) (m : ℤ_[7]) (a b c : ℤ)
    (h7 : qcT2ChowW (a : ZMod 7) (b : ZMod 7) (c : ZMod 7)
      (diskMod7Coords Q).1 (diskMod7Coords Q).2.1 (diskMod7Coords Q).2.2 ≠ 0) :
    qcT2ChowW (a : ℚ_[7]) (b : ℚ_[7]) (c : ℚ_[7])
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0 := by
  intro h0
  have hZ : qcT2ChowW (a : ℤ_[7]) (b : ℤ_[7]) (c : ℤ_[7])
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 = 0 := by
    apply PadicInt.coe_eq_zero.mp
    exact (map_qcT2ChowW (algebraMap ℤ_[7] ℚ_[7]) (a : ℤ_[7]) (b : ℤ_[7]) (c : ℤ_[7])
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2).trans (by
      rw [map_intCast, map_intCast, map_intCast]; exact h0)
  have hr := congrArg PadicInt.toZMod hZ
  have hrx : PadicInt.toZMod (diskParam Q m).1 = (diskMod7Coords Q).1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).xPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.1, (toZMod_diskSpec_coords Q).1]
  have hry : PadicInt.toZMod (diskParam Q m).2.1 = (diskMod7Coords Q).2.1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).yPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.1, (toZMod_diskSpec_coords Q).2.1]
  have hrz : PadicInt.toZMod (diskParam Q m).2.2 = (diskMod7Coords Q).2.2 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.2, (toZMod_diskSpec_coords Q).2.2]
  rw [map_qcT2ChowW, map_intCast, map_intCast, map_intCast, hrx, hry, hrz, map_zero] at hr
  exact h7 hr

lemma t3ChowW_ne_zero_of_mod7 (Q : Disk11) (m : ℤ_[7]) (a b c : ℤ)
    (h7 : qcT3ChowW (a : ZMod 7) (b : ZMod 7) (c : ZMod 7)
      (diskMod7Coords Q).1 (diskMod7Coords Q).2.1 (diskMod7Coords Q).2.2 ≠ 0) :
    qcT3ChowW (a : ℚ_[7]) (b : ℚ_[7]) (c : ℚ_[7])
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0 := by
  intro h0
  have hZ : qcT3ChowW (a : ℤ_[7]) (b : ℤ_[7]) (c : ℤ_[7])
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 = 0 := by
    apply PadicInt.coe_eq_zero.mp
    exact (map_qcT3ChowW (algebraMap ℤ_[7] ℚ_[7]) (a : ℤ_[7]) (b : ℤ_[7]) (c : ℤ_[7])
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2).trans (by
      rw [map_intCast, map_intCast, map_intCast]; exact h0)
  have hr := congrArg PadicInt.toZMod hZ
  have hrx : PadicInt.toZMod (diskParam Q m).1 = (diskMod7Coords Q).1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).xPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.1, (toZMod_diskSpec_coords Q).1]
  have hry : PadicInt.toZMod (diskParam Q m).2.1 = (diskMod7Coords Q).2.1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).yPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.1, (toZMod_diskSpec_coords Q).2.1]
  have hrz : PadicInt.toZMod (diskParam Q m).2.2 = (diskMod7Coords Q).2.2 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.2, (toZMod_diskSpec_coords Q).2.2]
  rw [map_qcT3ChowW, map_intCast, map_intCast, map_intCast, hrx, hry, hrz, map_zero] at hr
  exact h7 hr

lemma t2ChowW_pt_ne_zero_of_mod7 (Q B : Disk11) (m mB : ℤ_[7]) (c : ℤ)
    (h7 : let xb := (diskMod7Coords B).1; let yb := (diskMod7Coords B).2.1; let zb := (diskMod7Coords B).2.2
          let l1b := xb + yb + zb
          qcT2ChowW (-(yb + (c : ZMod 7) * zb)) l1b ((c : ZMod 7) * l1b)
            (diskMod7Coords Q).1 (diskMod7Coords Q).2.1 (diskMod7Coords Q).2.2 ≠ 0) :
    let pb := diskParam B mB
    qcT2ChowW (-(((pb.2.1 : ℚ_[7]) + (c : ℚ_[7]) * pb.2.2)) / ((pb.1 : ℚ_[7]) + pb.2.1 + pb.2.2)) 1 (c : ℚ_[7])
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0 := by
  intro pb h0
  let l1 : ℤ_[7] := pb.1 + pb.2.1 + pb.2.2
  have hl1_ne : (l1 : ℚ_[7]) ≠ 0 := by
    intro hl0; have hZ := congrArg PadicInt.toZMod (PadicInt.coe_eq_zero.mp hl0)
    have hrx : PadicInt.toZMod pb.1 = (diskMod7Coords B).1 := by
      change PadicInt.toZMod (evalPS (7 * mB) (dvd_mul_right 7 mB) (diskSpec B).xPS) = _
      rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.1, (toZMod_diskSpec_coords B).1]
    have hry : PadicInt.toZMod pb.2.1 = (diskMod7Coords B).2.1 := by
      change PadicInt.toZMod (evalPS (7 * mB) (dvd_mul_right 7 mB) (diskSpec B).yPS) = _
      rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.2.1, (toZMod_diskSpec_coords B).2.1]
    have hrz : PadicInt.toZMod pb.2.2 = (diskMod7Coords B).2.2 := by
      change PadicInt.toZMod (evalPS (7 * mB) (dvd_mul_right 7 mB) (diskSpec B).zPS) = _
      rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.2.2, (toZMod_diskSpec_coords B).2.2]
    simp only [l1, map_add, map_zero, hrx, hry, hrz] at hZ
    cases B <;> exact absurd hZ (by decide)
  have hhom : qcT2ChowW (-((pb.2.1 : ℚ_[7]) + (c : ℚ_[7]) * pb.2.2)) (l1 : ℚ_[7]) ((c : ℚ_[7]) * (l1 : ℚ_[7]))
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 =
      (l1 : ℚ_[7]) ^ 3 * qcT2ChowW (-(((pb.2.1 : ℚ_[7]) + (c : ℚ_[7]) * pb.2.2)) / (l1 : ℚ_[7])) 1 (c : ℚ_[7])
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 := by
    unfold qcT2ChowW; field_simp [hl1_ne]
  rw [show ((pb.1 : ℚ_[7]) + pb.2.1 + pb.2.2) = (l1 : ℚ_[7]) by simp [l1]] at h0
  rw [h0, mul_zero] at hhom
  have hZ : qcT2ChowW (-(pb.2.1 + (c : ℤ_[7]) * pb.2.2)) l1 ((c : ℤ_[7]) * l1)
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 = 0 := by
    apply PadicInt.coe_eq_zero.mp
    exact (map_qcT2ChowW (algebraMap ℤ_[7] ℚ_[7]) (-(pb.2.1 + (c : ℤ_[7]) * pb.2.2)) l1 ((c : ℤ_[7]) * l1)
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2).trans (by
      rw [map_neg, map_add, map_mul, map_mul, map_intCast]; exact hhom)
  have hr := congrArg PadicInt.toZMod hZ
  have hrx : PadicInt.toZMod (diskParam Q m).1 = (diskMod7Coords Q).1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).xPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.1, (toZMod_diskSpec_coords Q).1]
  have hry : PadicInt.toZMod (diskParam Q m).2.1 = (diskMod7Coords Q).2.1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).yPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.1, (toZMod_diskSpec_coords Q).2.1]
  have hrz : PadicInt.toZMod (diskParam Q m).2.2 = (diskMod7Coords Q).2.2 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.2, (toZMod_diskSpec_coords Q).2.2]
  have hbx : PadicInt.toZMod pb.1 = (diskMod7Coords B).1 := by
    change PadicInt.toZMod (evalPS (7 * mB) (dvd_mul_right 7 mB) (diskSpec B).xPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.1, (toZMod_diskSpec_coords B).1]
  have hby : PadicInt.toZMod pb.2.1 = (diskMod7Coords B).2.1 := by
    change PadicInt.toZMod (evalPS (7 * mB) (dvd_mul_right 7 mB) (diskSpec B).yPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.2.1, (toZMod_diskSpec_coords B).2.1]
  have hbz : PadicInt.toZMod pb.2.2 = (diskMod7Coords B).2.2 := by
    change PadicInt.toZMod (evalPS (7 * mB) (dvd_mul_right 7 mB) (diskSpec B).zPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.2.2, (toZMod_diskSpec_coords B).2.2]
  rw [map_qcT2ChowW, map_neg, map_add, map_mul, map_mul, map_intCast, map_zero] at hr
  simp only [l1, map_add, hrx, hry, hrz, hbx, hby, hbz] at hr
  exact h7 hr

lemma t3ChowW_pt_ne_zero_of_mod7 (Q B : Disk11) (m mB : ℤ_[7]) (c : ℤ)
    (h7 : let xb := (diskMod7Coords B).1; let yb := (diskMod7Coords B).2.1; let zb := (diskMod7Coords B).2.2
          let l1b := xb + yb + zb
          qcT3ChowW (-(yb + (c : ZMod 7) * zb)) l1b ((c : ZMod 7) * l1b)
            (diskMod7Coords Q).1 (diskMod7Coords Q).2.1 (diskMod7Coords Q).2.2 ≠ 0) :
    let pb := diskParam B mB
    qcT3ChowW (-(((pb.2.1 : ℚ_[7]) + (c : ℚ_[7]) * pb.2.2)) / ((pb.1 : ℚ_[7]) + pb.2.1 + pb.2.2)) 1 (c : ℚ_[7])
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0 := by
  intro pb h0
  let l1 : ℤ_[7] := pb.1 + pb.2.1 + pb.2.2
  have hl1_ne : (l1 : ℚ_[7]) ≠ 0 := by
    intro hl0; have hZ := congrArg PadicInt.toZMod (PadicInt.coe_eq_zero.mp hl0)
    have hrx : PadicInt.toZMod pb.1 = (diskMod7Coords B).1 := by
      change PadicInt.toZMod (evalPS (7 * mB) (dvd_mul_right 7 mB) (diskSpec B).xPS) = _
      rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.1, (toZMod_diskSpec_coords B).1]
    have hry : PadicInt.toZMod pb.2.1 = (diskMod7Coords B).2.1 := by
      change PadicInt.toZMod (evalPS (7 * mB) (dvd_mul_right 7 mB) (diskSpec B).yPS) = _
      rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.2.1, (toZMod_diskSpec_coords B).2.1]
    have hrz : PadicInt.toZMod pb.2.2 = (diskMod7Coords B).2.2 := by
      change PadicInt.toZMod (evalPS (7 * mB) (dvd_mul_right 7 mB) (diskSpec B).zPS) = _
      rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.2.2, (toZMod_diskSpec_coords B).2.2]
    simp only [l1, map_add, map_zero, hrx, hry, hrz] at hZ
    cases B <;> exact absurd hZ (by decide)
  have hhom : qcT3ChowW (-((pb.2.1 : ℚ_[7]) + (c : ℚ_[7]) * pb.2.2)) (l1 : ℚ_[7]) ((c : ℚ_[7]) * (l1 : ℚ_[7]))
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 =
      (l1 : ℚ_[7]) ^ 4 * qcT3ChowW (-(((pb.2.1 : ℚ_[7]) + (c : ℚ_[7]) * pb.2.2)) / (l1 : ℚ_[7])) 1 (c : ℚ_[7])
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 := by
    unfold qcT3ChowW; field_simp [hl1_ne]
  rw [show ((pb.1 : ℚ_[7]) + pb.2.1 + pb.2.2) = (l1 : ℚ_[7]) by simp [l1]] at h0
  rw [h0, mul_zero] at hhom
  have hZ : qcT3ChowW (-(pb.2.1 + (c : ℤ_[7]) * pb.2.2)) l1 ((c : ℤ_[7]) * l1)
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 = 0 := by
    apply PadicInt.coe_eq_zero.mp
    exact (map_qcT3ChowW (algebraMap ℤ_[7] ℚ_[7]) (-(pb.2.1 + (c : ℤ_[7]) * pb.2.2)) l1 ((c : ℤ_[7]) * l1)
      (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2).trans (by
      rw [map_neg, map_add, map_mul, map_mul, map_intCast]; exact hhom)
  have hr := congrArg PadicInt.toZMod hZ
  have hrx : PadicInt.toZMod (diskParam Q m).1 = (diskMod7Coords Q).1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).xPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.1, (toZMod_diskSpec_coords Q).1]
  have hry : PadicInt.toZMod (diskParam Q m).2.1 = (diskMod7Coords Q).2.1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).yPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.1, (toZMod_diskSpec_coords Q).2.1]
  have hrz : PadicInt.toZMod (diskParam Q m).2.2 = (diskMod7Coords Q).2.2 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.2, (toZMod_diskSpec_coords Q).2.2]
  have hbx : PadicInt.toZMod pb.1 = (diskMod7Coords B).1 := by
    change PadicInt.toZMod (evalPS (7 * mB) (dvd_mul_right 7 mB) (diskSpec B).xPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.1, (toZMod_diskSpec_coords B).1]
  have hby : PadicInt.toZMod pb.2.1 = (diskMod7Coords B).2.1 := by
    change PadicInt.toZMod (evalPS (7 * mB) (dvd_mul_right 7 mB) (diskSpec B).yPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.2.1, (toZMod_diskSpec_coords B).2.1]
  have hbz : PadicInt.toZMod pb.2.2 = (diskMod7Coords B).2.2 := by
    change PadicInt.toZMod (evalPS (7 * mB) (dvd_mul_right 7 mB) (diskSpec B).zPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec B).coeff0_coords.2.2, (toZMod_diskSpec_coords B).2.2]
  rw [map_qcT3ChowW, map_neg, map_add, map_mul, map_mul, map_intCast, map_zero] at hr
  simp only [l1, map_add, hrx, hry, hrz, hbx, hby, hbz] at hr
  exact h7 hr

/-- Universal helper: `direct_split_T2_of_three_disks` + `henselRootPSFrom_spec` uniqueness for `T₂` (`V0`, `V1`, `P4`). -/
theorem direct_T2_hensel (Q : Disk11) (lam : ℤ)
    (invD5 : ModSer5) (pw5 qv5 : Fin 3 → ModSer5) (invDisc5 : ModSer5) (va5 : Fin 3 → ModSer5)
    (hinvD : t2DenW (diskX5 Q) (diskY5 Q) (diskZ5 Q) * invD5 = 1)
    (hpw : ∀ i : Fin 3,
      let x := diskX5 Q; let y := diskY5 Q; let z := diskZ5 Q
      let L : ModSer5 := (lam : ModSer5)
      (![-(t2E3yw x y z + L * qcT2M12w x y z + L ^ 2 * qcT2M21w x y z + L ^ 3 * t2E3w x y z) * invD5,
         (t2E2yw x y z + L * qcT2M11w x y z + L ^ 2 * t2E2w x y z) * invD5,
         -(t2E1yw x y z + L * t2E1w x y z) * invD5] : Fin 3 → ModSer5) i = pw5 i)
    (hqv : ∀ i : Fin 3,
      let x := diskX5 Q; let y := diskY5 Q; let z := diskZ5 Q
      let L : ModSer5 := (lam : ModSer5)
      (![(qcT2M12w x y z + 2 * L * qcT2M21w x y z + 3 * L ^ 2 * t2E3w x y z) * invD5,
         -(qcT2M11w x y z + 2 * L * t2E2w x y z) * invD5,
         t2E1w x y z * invD5] : Fin 3 → ModSer5) i = qv5 i)
    (hinvDisc : (quotMulMat pw5 (quotDeriv pw5)).det * invDisc5 = 1)
    (hva : ∀ i, invDisc5 * quotAdj pw5 (quotDeriv pw5) qv5 i = va5 i)
    (B : Fin 3 → Disk11) (w0 : Fin 3 → ZMod 7) (hw0_inj : Function.Injective w0)
    (hw0_root : ∀ i : Fin 3, (w0 i) ^ 3 + mod5To7 (pw5 2).c0 * (w0 i) ^ 2 +
      mod5To7 (pw5 1).c0 * (w0 i) + mod5To7 (pw5 0).c0 = 0)
    (hw0_deriv : ∀ i : Fin 3, 3 * (w0 i) ^ 2 + 2 * mod5To7 (pw5 2).c0 * (w0 i) + mod5To7 (pw5 1).c0 ≠ 0)
    (hmatch : ∀ i : Fin 3,
      let v0 := mod5To7 (va5 0).c0 + mod5To7 (va5 1).c0 * w0 i + mod5To7 (va5 2).c0 * (w0 i) ^ 2
      let u0 := w0 i - (lam : ZMod 7) * v0
      ProjEq (1 - u0 - v0) u0 v0 (diskF7Pt (B i)).1 (diskF7Pt (B i)).2.1 (diskF7Pt (B i)).2.2)
    (FPw5 : Stage2.V 3 ModSer5)
    (hFPw5 : ∀ e, toModSer5 (fPwCubicPS Q lam e) = FPw5 e)
    (m4 : Fin 3 → ℕ) (s5 : Fin 3 → ModSer5)
    (hs5_0 : ∀ i, (s5 i).c0 = 0)
    (hg0 : ∀ i, mod5To7 (Stage2.evalV 3 (Stage2.mapV 3 modSer5ConstHom FPw5)
      (diskX5 (B i)) (diskY5 (B i)) (diskZ5 (B i))).c0 = 0)
    (hg1 : ∀ i, mod5To7 (Stage2.evalV 3 (Stage2.mapV 3 modSer5ConstHom FPw5)
      (diskX5 (B i)) (diskY5 (B i)) (diskZ5 (B i))).c1 ≠ 0)
    (hm4_ev : ∀ i, evalModSer5AtSevenMul (Stage2.evalV 3 (Stage2.mapV 3 modSer5ConstHom FPw5)
      (diskX5 (B i)) (diskY5 (B i)) (diskZ5 (B i))) (m4 i : ZMod (7 ^ 5)) = 0)
    (hvan5 : ∀ i, Stage2.evalV 3 FPw5 ((shiftModSer9To5 (coordsN9 (B i)).1 (m4 i)).comp (s5 i))
      ((shiftModSer9To5 (coordsN9 (B i)).2.1 (m4 i)).comp (s5 i))
      ((shiftModSer9To5 (coordsN9 (B i)).2.2 (m4 i)).comp (s5 i)) = 0) :
    ∃ (m0 : Fin 3 → ℤ_[7])
      (h0 : ∀ i, evalPS (7 * m0 i) (dvd_mul_right 7 (m0 i))
        (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (fPwCubicPS Q lam)) (B i)) = 0)
      (h1 : ∀ i, PadicInt.toZMod (PowerSeries.coeff 1
        (shiftPS (m0 i) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (fPwCubicPS Q lam)) (B i)))) ≠ 0),
      (∀ i, PadicInt.toZModPow 4 (m0 i) = (m4 i : ZMod (7 ^ 4))) ∧
      (∀ i, toModSer5 (henselRootPSFrom 3 (fPwCubicPS Q lam) (B i) (m0 i) (h0 i) (h1 i)) = s5 i) ∧
      ∀ (m : ℤ_[7]) (T2_div : Stage2.Div ℚ_[7])
        (_hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2)
          (fun a b c => qcT2ChowW a b c (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2)),
        let mR : Fin 3 → ℤ_[7] := fun i => m0 i + m * evalPS (7 * m) (dvd_mul_right 7 m)
          (henselRootPSFromTilde 3 (fPwCubicPS Q lam) (B i) (m0 i) (h0 i) (h1 i))
        T2_div = ∑ i : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B i) (mR i))) 1 ∧
        ∀ i : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mR i)) =
          mod5To4 (henselM5 (m4 i) (s5 i) (PadicInt.toZModPow 5 m)) := by
  rcases toModSer5_t2PwQv Q lam invD5 hinvD pw5 qv5 hpw hqv with ⟨hPw_ms5, hQv_ms5⟩
  rcases certify_chowVA0 (t2PwPS Q lam) (t2QvPS Q lam) pw5 qv5 invDisc5 va5 hPw_ms5 hQv_ms5 hinvDisc hva with
    ⟨hD_unit, hVA_ms5, hVA_m⟩
  let vA := chowVA 0 (t2PwPS Q lam) (t2QvPS Q lam) (fun _ h => by omega) hD_unit (fun _ _ h => by omega)
  have hroots : ∀ i : Fin 3, ∃ (m0 : ℤ_[7])
      (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (fPwCubicPS Q lam)) (B i)) = 0)
      (h1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (fPwCubicPS Q lam)) (B i)))) ≠ 0),
      PadicInt.toZModPow 4 m0 = (m4 i : ZMod (7 ^ 4)) ∧
      toModSer5 (henselRootPSFrom 3 (fPwCubicPS Q lam) (B i) m0 h0 h1) = s5 i ∧
      ∀ m : ℤ_[7], mod5To4 (PadicInt.toZModPow 5 (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m)
        (henselRootPSFromTilde 3 (fPwCubicPS Q lam) (B i) m0 h0 h1))) =
        mod5To4 (henselM5 (m4 i) (s5 i) (PadicInt.toZModPow 5 m)) := fun i =>
    certify_hensel_root (fPwCubicPS Q lam) FPw5 hFPw5 (B i) (m4 i) (s5 i) (hs5_0 i) (hg0 i) (hg1 i) (hm4_ev i) (hvan5 i)
  choose m0 h0 h1 hm4 hs5 hmod4 using hroots
  refine ⟨m0, h0, h1, hm4, hs5, fun m T2_div hT2 => ?_⟩
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  have hPw7 : ∀ i, PadicInt.toZMod (ev (t2PwPS Q lam i)) = mod5To7 (pw5 i).c0 := fun i =>
    toZMod_evalPS_of_ms5 (hPw_ms5 i) m
  have hVA7 : ∀ i, PadicInt.toZMod (ev (vA i)) = mod5To7 (va5 i).c0 := fun i =>
    toZMod_evalPS_of_ms5 (hVA_ms5 i) m
  rcases direct_split_T2_of_three_disks T2_div _ _ hT2 lam (ev ∘ t2PwPS Q lam) (ev ∘ t2QvPS Q lam) (ev ∘ vA)
    (t2_chow_poly_spec Q lam m) (hVA_m m).2 B w0 hw0_inj
    (fun i => by simpa [hPw7] using hw0_root i)
    (fun i => by simpa [hPw7] using hw0_deriv i)
    (fun i => by simpa [hVA7] using hmatch i) with ⟨mB, hT2_eq, hmB_van⟩
  have hmB_eq : ∀ i : Fin 3, mB i = m0 i + m * ev (henselRootPSFromTilde 3 (fPwCubicPS Q lam) (B i) (m0 i) (h0 i) (h1 i)) := fun i => by
    have hspec := (henselRootPSFrom_spec 3 (fPwCubicPS Q lam) (B i) (m0 i) (h0 i) (h1 i) m).2.1 (mB i)
    refine hspec ?_
    rw [evalV_fPwCubicPS Q lam m _ _ _ (qfPoly_diskParam (B i) (mB i))]
    exact hmB_van i
  refine ⟨?_, fun i => hmod4 i m⟩
  rw [hT2_eq]; refine Finset.sum_congr rfl fun i _ => by rw [hmB_eq i]

/-- Universal helper: direct 2-split of `tanResDivQ7 Q m` (`tan(V0)`, `tan(V2)`, `tan(P2)`). -/
theorem direct_tanRes_hensel (Q S1 S2 : Disk11) (h1Q : S1 ≠ Q) (h2Q : S2 ≠ Q) (h12 : S1 ≠ S2)
    (h10 : S1 ≠ .P0) (h20 : S2 ≠ .P0)
    (Ltan5 : Stage2.V 1 ModSer5)
    (hLtan5 : ∀ e, toModSer5 (tanLineCoordsV1 (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS e) = Ltan5 e)
    (m4_1 m4_2 : ℕ) (s5_1 s5_2 : ModSer5)
    (hs1_0 : s5_1.c0 = 0) (hs2_0 : s5_2.c0 = 0)
    (hg0_1 : mod5To7 (Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom Ltan5) (diskX5 S1) (diskY5 S1) (diskZ5 S1)).c0 = 0)
    (hg1_1 : mod5To7 (Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom Ltan5) (diskX5 S1) (diskY5 S1) (diskZ5 S1)).c1 ≠ 0)
    (hm4_1 : evalModSer5AtSevenMul (Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom Ltan5) (diskX5 S1) (diskY5 S1) (diskZ5 S1)) (m4_1 : ZMod (7 ^ 5)) = 0)
    (hvan1 : Stage2.evalV 1 Ltan5 ((shiftModSer9To5 (coordsN9 S1).1 m4_1).comp s5_1)
      ((shiftModSer9To5 (coordsN9 S1).2.1 m4_1).comp s5_1) ((shiftModSer9To5 (coordsN9 S1).2.2 m4_1).comp s5_1) = 0)
    (hg0_2 : mod5To7 (Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom Ltan5) (diskX5 S2) (diskY5 S2) (diskZ5 S2)).c0 = 0)
    (hg1_2 : mod5To7 (Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom Ltan5) (diskX5 S2) (diskY5 S2) (diskZ5 S2)).c1 ≠ 0)
    (hm4_2 : evalModSer5AtSevenMul (Stage2.evalV 1 (Stage2.mapV 1 modSer5ConstHom Ltan5) (diskX5 S2) (diskY5 S2) (diskZ5 S2)) (m4_2 : ZMod (7 ^ 5)) = 0)
    (hvan2 : Stage2.evalV 1 Ltan5 ((shiftModSer9To5 (coordsN9 S2).1 m4_2).comp s5_2)
      ((shiftModSer9To5 (coordsN9 S2).2.1 m4_2).comp s5_2) ((shiftModSer9To5 (coordsN9 S2).2.2 m4_2).comp s5_2) = 0)
    (m : ℤ_[7]) :
    ∃ m1 m2 : ℤ_[7],
      Disjoint (ptDiv0Q7 Q m).1.support (subD0Q7 2 (tanResDivQ7 Q m) (degDiv_tanResDivQ7 Q m)).1.support ∧
      h7LocQ7 (ptDiv0Q7 Q m) (subD0Q7 2 (tanResDivQ7 Q m) (degDiv_tanResDivQ7 Q m)) =
        h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 S1) + h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(S1, m1, 0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 S2) + h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(S2, m2, 0)], degDiv_tinyDiv _⟩ ∧
      mod5To4 (PadicInt.toZModPow 5 m1) = mod5To4 (henselM5 m4_1 s5_1 (PadicInt.toZModPow 5 m)) ∧
      mod5To4 (PadicInt.toZModPow 5 m2) = mod5To4 (henselM5 m4_2 s5_2 (PadicInt.toZModPow 5 m)) := by
  let LtanPS := tanLineCoordsV1 (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS
  rcases certify_hensel_root LtanPS Ltan5 hLtan5 S1 m4_1 s5_1 hs1_0 hg0_1 hg1_1 hm4_1 hvan1 with ⟨m01, h01, h11, _, _, hmod1⟩
  rcases certify_hensel_root LtanPS Ltan5 hLtan5 S2 m4_2 s5_2 hs2_0 hg0_2 hg1_2 hm4_2 hvan2 with ⟨m02, h02, h12', _, _, hmod2⟩
  let m1 := m01 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LtanPS S1 m01 h01 h11)
  let m2 := m02 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LtanPS S2 m02 h02 h12')
  have hL_eq : Stage2.mapV 1 (evalPS (7 * m) (dvd_mul_right 7 m)) LtanPS =
      tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 := by
    dsimp only [LtanPS, tanLineCoordsV1, Stage2.linFormV1]
    rw [Stage2.mapV_add, Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_smul, Stage2.mapV_smul,
      Stage2.mapV_monToV, Stage2.mapV_monToV, Stage2.mapV_monToV]
    simp only [qfDx, qfDy, qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg]; rfl
  have hordQ : (2 : ℤ) ≤ Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
      (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2)) (tanLineCoordsV1_ne_zero Q m)
      (Stage2.ptPlace (diskParamPt Q m)) := by
    simpa using tanLine_two_le_divHom Q m (Stage2.ptPlace (diskParamPt Q m))
  have hord1 : (1 : ℤ) ≤ Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
      (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2)) (tanLineCoordsV1_ne_zero Q m)
      (Stage2.ptPlace (diskParamPt S1 m1)) := by
    have h := (henselRootPSFrom_spec 1 LtanPS S1 m01 h01 h11 m).2.2 (hL_eq.symm ▸ tanLineCoordsV1_ne_zero Q m)
    have hdiv : Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 1 (evalPS (7 * m) (dvd_mul_right 7 m)) LtanPS))
        (hL_eq.symm ▸ tanLineCoordsV1_ne_zero Q m) =
        Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
          (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2)) (tanLineCoordsV1_ne_zero Q m) := by
      congr 1; rw [hL_eq]
    rw [hdiv] at h; exact le_of_eq h.symm
  have hord2 : (1 : ℤ) ≤ Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
      (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2)) (tanLineCoordsV1_ne_zero Q m)
      (Stage2.ptPlace (diskParamPt S2 m2)) := by
    have h := (henselRootPSFrom_spec 1 LtanPS S2 m02 h02 h12' m).2.2 (hL_eq.symm ▸ tanLineCoordsV1_ne_zero Q m)
    have hdiv : Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 1 (evalPS (7 * m) (dvd_mul_right 7 m)) LtanPS))
        (hL_eq.symm ▸ tanLineCoordsV1_ne_zero Q m) =
        Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
          (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2)) (tanLineCoordsV1_ne_zero Q m) := by
      congr 1; rw [hL_eq]
    rw [hdiv] at h; exact le_of_eq h.symm
  have hsplit : tanResDivQ7 Q m = Finsupp.single (Stage2.ptPlace (diskParamPt S1 m1)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt S2 m2)) 1 := by
    unfold tanResDivQ7
    rw [tanLine_div_eq_two_pts h1Q h2Q h12 (tanLineCoordsV1_ne_zero Q m) hordQ hord1 hord2]; abel
  rcases h7LocQ7_ptDiv0_direct_tanRes_split Q S1 S2 m m1 m2 hsplit h1Q h10 h2Q h20 with ⟨hd, hv⟩
  exact ⟨m1, m2, hd, hv, hmod1 m, hmod2 m⟩

/-- Pointwise version of `chow_moving_v3` at a single fixed `(m, E)` (works for both `r = 0` and `r > 0`). -/
theorem chow_moving_v3_at {d : ℕ} (_hd9 : d ≤ 9) (lam : ℤ)
    (R_eff : Stage2.Div ℚ_[7]) (hR_deg : Stage2.degDiv R_eff = 9 - d)
    (e0 : Stage2.V 3 ℤ_[7]) (b : Fin d → Stage2.V 3 ℤ_[7])
    (he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) e0 ∈ Stage2.homSpace 3 R_eff)
    (hb_R : ∀ s : Fin d, Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (b s) ∈ Stage2.homSpace 3 R_eff)
    (Pw vA : Fin d → PowerSeries ℤ_[7])
    (hM_det : PadicInt.toZMod (PowerSeries.constantCoeff (chowEvalMat lam Pw vA b).det) ≠ 0)
    (B3 : Fin 3 → Disk11) (hB3_inj : Function.Injective B3) (m0 : Fin 3 → ℤ_[7])
    (hq0_mod7 : Stage2.mapV 3 PadicInt.toZMod
      (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF lam Pw vA e0 b hM_det)) ≠ 0)
    (hB3_van : ∀ j : Fin 3,
      evalPS (7 * m0 j) (dvd_mul_right 7 (m0 j))
        (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff (chowMovingF lam Pw vA e0 b hM_det)) (B3 j)) = 0)
    (hB3_simp : ∀ j : Fin 3,
      PadicInt.toZMod (PowerSeries.coeff 1
        (shiftPS (m0 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff
          (chowMovingF lam Pw vA e0 b hM_det)) (B3 j)))) ≠ 0)
    (m : ℤ_[7]) (E : Stage2.Div ℚ_[7]) (hE_deg : Stage2.degDiv E = d)
    (hE_le :
      let ev := evalPS (7 * m) (dvd_mul_right 7 m)
      let φQ := algebraMap ℤ_[7] ℚ_[7]
      let xQ := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
      let yQ := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
      ∀ (f : Stage2.V 3 ℤ_[7]) (hfQ : Stage2.mapV 3 φQ f ≠ 0),
        evalV3_quot (ev ∘ Pw) f (ev ∘ xQ) (ev ∘ yQ) (ev ∘ vA) = 0 →
        E ≤ Stage2.divHom 3 (Stage2.mapV 3 φQ f) hfQ)
    (hR_disj_E : Disjoint R_eff.support E.support)
    (hR_disj_B : ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (B3 j) m') ∉ R_eff.support)
    (hE_disj_B : ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (B3 j) m') ∉ E.support) :
    let fA := chowMovingF lam Pw vA e0 b hM_det
    let sTilde : Fin 3 → PowerSeries ℤ_[7] := fun j =>
      henselRootPSFromTilde 3 fA (B3 j) (m0 j) (hB3_van j) (hB3_simp j)
    let fAm := Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) fA
    let fAmQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fAm
    ∃ hfAmQ : fAmQ ≠ 0,
      Stage2.divHom 3 fAmQ hfAmQ =
        R_eff + E +
          ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j)
            (m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (sTilde j)))) (1 : ℤ) := by
  intro fA sTilde fAm fAmQ
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let φQ := algebraMap ℤ_[7] ℚ_[7]
  let xQ := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
  let yQ := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
  let rhs : Fin d → PowerSeries ℤ_[7] :=
    fun i => -evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C e0) xQ yQ vA i
  let beta := solveMatPS (chowEvalMat lam Pw vA b) hM_det rhs
  have hmod7 : Stage2.mapV 3 PadicInt.toZMod fAm =
      Stage2.mapV 3 PadicInt.toZMod (Stage2.mapV 3 PowerSeries.constantCoeff fA) := by
    funext e; simp [fAm, Stage2.mapV, toZMod_evalPS]
  have hfAmQ : fAmQ ≠ 0 := fun h0 => hq0_mod7 (by
    rw [← hmod7]; funext e
    have he : ((fAm e : ℤ_[7]) : ℚ_[7]) = 0 := congrFun h0 e
    simp only [Stage2.mapV, Pi.zero_apply]
    rw [PadicInt.coe_eq_zero.mp he, map_zero])
  refine ⟨hfAmQ, ?_⟩
  have hR_le : R_eff ≤ Stage2.divHom 3 fAmQ hfAmQ := by
    have hmem : fAmQ ∈ Stage2.homSpace 3 R_eff := by
      have hfAm_eq : fAm = e0 + ∑ s : Fin d, ev (beta s) • b s := by
        funext e; simp [fAm, fA, chowMovingF, beta, rhs, xQ, yQ, Stage2.mapV, ev, map_add, map_sum, evalPS_C]
      have hmap_sum : ∀ (S : Finset (Fin d)) (g : Fin d → Stage2.V 3 ℤ_[7]),
          Stage2.mapV 3 φQ (∑ s ∈ S, g s) = ∑ s ∈ S, Stage2.mapV 3 φQ (g s) := fun S g => by
        funext e; simp [Stage2.mapV, map_sum]
      change Stage2.mapV 3 φQ fAm ∈ Stage2.homSpace 3 R_eff
      rw [hfAm_eq, Stage2.mapV_add, hmap_sum]
      refine Submodule.add_mem _ he0_R (Submodule.sum_mem _ fun s _ => ?_)
      rw [Stage2.mapV_smul]; exact Submodule.smul_mem _ _ (hb_R s)
    exact hmem hfAmQ
  have hvan_PS : evalV3_quot Pw fA xQ yQ vA = 0 := by
    have hlin : ∀ (u1 u2 : Stage2.V 3 (PowerSeries ℤ_[7])),
        evalV3_quot Pw (u1 + u2) xQ yQ vA =
          evalV3_quot Pw u1 xQ yQ vA + evalV3_quot Pw u2 xQ yQ vA := fun u1 u2 => by
      funext i; simp only [evalV3_quot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hsm : ∀ (c : PowerSeries ℤ_[7]) (u : Stage2.V 3 (PowerSeries ℤ_[7])),
        evalV3_quot Pw (c • u) xQ yQ vA = c • evalV3_quot Pw u xQ yQ vA := fun c u => by
      funext i; simp only [evalV3_quot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    have hsum : ∀ (S : Finset (Fin d)) (g : Fin d → Stage2.V 3 (PowerSeries ℤ_[7])),
        evalV3_quot Pw (∑ s ∈ S, g s) xQ yQ vA = ∑ s ∈ S, evalV3_quot Pw (g s) xQ yQ vA := by
      intro S g
      induction S using Finset.induction_on with
      | empty => funext i; simp [evalV3_quot]
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih]
    rw [show fA = Stage2.mapV 3 PowerSeries.C e0 +
        ∑ s : Fin d, beta s • Stage2.mapV 3 PowerSeries.C (b s) from rfl, hlin, hsum]
    funext i
    have hsol := congrFun (mulVec_solveMatPS (chowEvalMat lam Pw vA b) hM_det rhs) i
    simp only [Matrix.mulVec, dotProduct, chowEvalMat, Matrix.of_apply, rhs, Pi.add_apply,
      Finset.sum_apply, Pi.zero_apply] at hsol ⊢
    simp_rw [hsm, Pi.smul_apply, smul_eq_mul]
    have hswap : ∑ s : Fin d, beta s * evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C (b s)) xQ yQ vA i =
        ∑ s : Fin d, evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C (b s)) xQ yQ vA i * beta s :=
      Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [hswap]
    dsimp only [beta, xQ, yQ, chowEvalMat, rhs] at hsol ⊢
    linear_combination hsol
  have hE_le' : E ≤ Stage2.divHom 3 fAmQ hfAmQ := by
    refine hE_le fAm hfAmQ ?_
    have h := congrArg (fun g : Fin d → PowerSeries ℤ_[7] => fun i => ev (g i)) hvan_PS
    rw [map_evalV3_quot ev Pw fA xQ yQ vA] at h
    exact h.trans (by funext i; simp)
  let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * ev (sTilde j)
  have hB_one : ∀ j : Fin 3, Stage2.divHom 3 fAmQ hfAmQ (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) = 1 :=
    fun j => (henselRootPSFrom_spec 3 fA (B3 j) (m0 j) (hB3_van j) (hB3_simp j) m).2.2 hfAmQ
  have hB_inj : Function.Injective (fun j : Fin 3 => Stage2.ptPlace (diskParamPt (B3 j) (mB j))) :=
    fun _ _ hij => hB3_inj (ptPlace_diskParamPt_inj hij).1
  let RHS := R_eff + E +
    ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) (1 : ℤ)
  have hRHS_le : RHS ≤ Stage2.divHom 3 fAmQ hfAmQ := by
    intro pl
    simp only [RHS, Finsupp.add_apply, Finset.sum_apply']
    by_cases hR : pl ∈ R_eff.support
    · have hE0 : E pl = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hR_disj_E hR)
      have hB0 : ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) (1 : ℤ) pl = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hne : Stage2.ptPlace (diskParamPt (B3 j) (mB j)) ≠ pl := fun h => hR_disj_B j (mB j) (h ▸ hR)
          simp [hne]
      rw [hE0, hB0, add_zero, add_zero]; exact hR_le pl
    · have hR0 : R_eff pl = 0 := Finsupp.notMem_support_iff.mp hR
      by_cases hD : pl ∈ E.support
      · have hB0 : ∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (diskParamPt (B3 j) (mB j))) (1 : ℤ) pl = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hne : Stage2.ptPlace (diskParamPt (B3 j) (mB j)) ≠ pl := fun h => hE_disj_B j (mB j) (h ▸ hD)
            simp [hne]
        rw [hR0, zero_add, hB0, add_zero]; exact hE_le' pl
      · have hE0 : E pl = 0 := Finsupp.notMem_support_iff.mp hD
        rw [hR0, hE0, add_zero, zero_add]
        by_cases hB : ∃ j : Fin 3, Stage2.ptPlace (diskParamPt (B3 j) (mB j)) = pl
        · rcases hB with ⟨j, rfl⟩
          rw [Finset.sum_eq_single j]
          · simp only [Finsupp.single_eq_same]; rw [hB_one j]
          · intro k _ hkj
            have hne : Stage2.ptPlace (diskParamPt (B3 k) (mB k)) ≠ Stage2.ptPlace (diskParamPt (B3 j) (mB j)) :=
              fun h => hkj (hB_inj h)
            simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ j) hnot
        · push Not at hB
          rw [Finset.sum_eq_zero fun j _ => by simp [hB j]]
          exact Stage2.divHom_nonneg 3 fAmQ hfAmQ pl
  have hdeg_eq : Stage2.degDiv RHS = Stage2.degDiv (Stage2.divHom 3 fAmQ hfAmQ) := by
    rw [Stage2.degDiv_divHom]
    simp only [RHS, map_add, map_sum, Stage2.degDiv_single, Stage2.placeDeg_ptPlace, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hR_deg, hE_deg]
    omega
  exact (Stage2.eq_of_le_of_degDiv_eq hRHS_le hdeg_eq).symm

/-- Universal `r = 0` moving-cubic certifier with explicit `M5_lit` & `rhs5_lit` for instant `decide +kernel`! -/
theorem moving_chow_cubic_cert {d : ℕ} (hd2 : 2 ≤ d) (hd9 : d ≤ 9) (Q : Disk11) (lam : ℤ)
    (Pw Qv : Fin d → PowerSeries ℤ_[7]) (pw5 qv5 : Fin d → ModSer5) (invDisc5 : ModSer5) (va5 : Fin d → ModSer5)
    (hPw : ∀ i, toModSer5 (Pw i) = pw5 i) (hQv : ∀ i, toModSer5 (Qv i) = qv5 i)
    (hinvDisc : (quotMulMat pw5 (quotDeriv pw5)).det * invDisc5 = 1)
    (hva : ∀ i, invDisc5 * quotAdj pw5 (quotDeriv pw5) qv5 i = va5 i)
    (rlines : List (Fin 4)) (fix : List (Disk11 × ℤ)) (B3 : Fin 3 → Disk11)
    (hB3_inj : Function.Injective B3)
    (hfix_Q : ∀ bk ∈ fix, bk.1 ≠ Q) (hfix_0 : ∀ bk ∈ fix, bk.1 ≠ .P0)
    (hB3_Q : ∀ j : Fin 3, B3 j ≠ Q) (hB3_0 : ∀ j : Fin 3, B3 j ≠ .P0)
    (hdeg_sum : (3 : ℤ) * rlines.length + (fix.map Prod.snd).sum + (d : ℤ) = 9)
    (e0Z : Stage2.V 3 ℤ) (bZ : Fin d → Stage2.V 3 ℤ)
    (he0_R : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z) ∈
      Stage2.homSpace 3 ((rlines.map (RLineF ℚ_[7])).sum +
        (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum))
    (hb_R : ∀ s : Fin d, Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)) ∈
      Stage2.homSpace 3 ((rlines.map (RLineF ℚ_[7])).sum +
        (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum))
    (M5_lit : Matrix (Fin d) (Fin d) ModSer5) (rhs5_lit beta5 : Fin d → ModSer5) (fA5 : Stage2.V 3 ModSer5)
    (hM5_eq :
      let xQ5 : Fin d → ModSer5 := quotOne - quotW + ((lam - 1 : ℤ) : ModSer5) • va5
      let yQ5 : Fin d → ModSer5 := quotW - (lam : ModSer5) • va5
      ∀ i j : Fin d, evalV3_quot pw5 (Stage2.mapV 3 (Int.castRingHom ModSer5) (bZ j)) xQ5 yQ5 va5 i = M5_lit i j)
    (hrhs5_eq :
      let xQ5 : Fin d → ModSer5 := quotOne - quotW + ((lam - 1 : ℤ) : ModSer5) • va5
      let yQ5 : Fin d → ModSer5 := quotW - (lam : ModSer5) • va5
      ∀ i : Fin d, -evalV3_quot pw5 (Stage2.mapV 3 (Int.castRingHom ModSer5) e0Z) xQ5 yQ5 va5 i = rhs5_lit i)
    (hM_det5 : mod5To7 M5_lit.det.c0 ≠ 0)
    (hM_sol5 : M5_lit *ᵥ beta5 = rhs5_lit)
    (hfA5 : ∀ e, (e0Z e : ModSer5) + ∑ s : Fin d, beta5 s * (bZ s e : ModSer5) = fA5 e)
    (hfA_Q5 fA_P05 : ModSer5)
    (hfA_Q5_eq : Stage2.evalV 3 fA5 (diskX5 Q) (diskY5 Q) (diskZ5 Q) = hfA_Q5)
    (hfA_P05_eq : Stage2.evalV 3 fA5 1 0 0 = fA_P05)
    (hfA_Q_u : mod5To7 hfA_Q5.c0 ≠ 0) (hfA_P0_u : mod5To7 fA_P05.c0 ≠ 0)
    (m4 : Fin 3 → ℕ) (s5 : Fin 3 → ModSer5)
    (hs5_0 : ∀ j, (s5 j).c0 = 0)
    (hg0 : ∀ j, mod5To7 (Stage2.evalV 3 (Stage2.mapV 3 modSer5ConstHom fA5)
      (diskX5 (B3 j)) (diskY5 (B3 j)) (diskZ5 (B3 j))).c0 = 0)
    (hg1 : ∀ j, mod5To7 (Stage2.evalV 3 (Stage2.mapV 3 modSer5ConstHom fA5)
      (diskX5 (B3 j)) (diskY5 (B3 j)) (diskZ5 (B3 j))).c1 ≠ 0)
    (hm4_ev : ∀ j, evalModSer5AtSevenMul (Stage2.evalV 3 (Stage2.mapV 3 modSer5ConstHom fA5)
      (diskX5 (B3 j)) (diskY5 (B3 j)) (diskZ5 (B3 j))) (m4 j : ZMod (7 ^ 5)) = 0)
    (hvan5 : ∀ j, Stage2.evalV 3 fA5 ((shiftModSer9To5 (coordsN9 (B3 j)).1 (m4 j)).comp (s5 j))
      ((shiftModSer9To5 (coordsN9 (B3 j)).2.1 (m4 j)).comp (s5 j))
      ((shiftModSer9To5 (coordsN9 (B3 j)).2.2 (m4 j)).comp (s5 j)) = 0)
    (hR_disj_B : ∀ (j : Fin 3) (m' : ℤ_[7]),
      Stage2.ptPlace (diskParamPt (B3 j) m') ∉ ((rlines.map (RLineF ℚ_[7])).sum +
        (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support)
    (m : ℤ_[7]) (E : Stage2.Div ℚ_[7]) (denW : ℚ_[7]) (chowW : ℚ_[7] → ℚ_[7] → ℚ_[7] → ℚ_[7])
    (hE : IsChowWDiv d E denW chowW)
    (hchow_poly :
      let φ : ℤ_[7] →+* ℚ_[7] := algebraMap ℤ_[7] ℚ_[7]
      let ev := evalPS (7 * m) (dvd_mul_right 7 m)
      ∃ chowP : Polynomial (Polynomial ℚ_[7]),
        (∀ t c : ℚ_[7], chowW (-t) 1 c = (chowP.eval (Polynomial.C c)).eval t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ d) * (chowW (-t) 1 (lam : ℚ_[7]) / denW) =
          evalMonic (fun i => φ (ev (Pw i))) t) ∧
        (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (d - 1)) *
          ((Polynomial.derivative chowP).eval (Polynomial.C (lam : ℚ_[7]))).eval t / denW =
          evalQuot (fun i => φ (ev (Qv i))) t))
    (hR_disj_E : Disjoint ((rlines.map (RLineF ℚ_[7])).sum +
      (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support)
    (hE_disj_B : ∀ (j : Fin 3) (m' : ℤ_[7]), Stage2.ptPlace (diskParamPt (B3 j) m') ∉ E.support) :
    ∃ (fQm fP0m : ℤ_[7]) (mB : Fin 3 → ℤ_[7]),
      PadicInt.toZMod fQm ≠ 0 ∧ PadicInt.toZMod fP0m ≠ 0 ∧
      PadicInt.toZModPow 5 fQm = evalModSer5AtSevenMul hfA_Q5 (PadicInt.toZModPow 5 m) ∧
      PadicInt.toZModPow 5 fP0m = evalModSer5AtSevenMul fA_P05 (PadicInt.toZModPow 5 m) ∧
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (m4 j) (s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 Q m).1.support (subD0Q7 d E hE.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 Q m) (subD0Q7 d E hE.deg) =
        log7 (((fQm : ℚ_[7]) / (((diskParam Q m).1 : ℚ_[7]) + (diskParam Q m).2.1 + (diskParam Q m).2.2) ^ 3) /
              (fP0m : ℚ_[7])) +
        ((rlines.length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 Q m) baseOffsetQ7 +
        (rlines.map (fun l => h7LocQ7 (ptDiv0Q7 Q m) (rlineWDiv l))).sum -
        (fix.map (fun bk => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 (B3 j)) +
          h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B3 j, mB j, 0)], degDiv_tinyDiv _⟩) := by
  rcases certify_chowVA0 Pw Qv pw5 qv5 invDisc5 va5 hPw hQv hinvDisc hva with ⟨hD_unit, hVA_ms5, hVA_m⟩
  let vA := chowVA 0 Pw Qv (fun _ h => by omega) hD_unit (fun _ _ h => by omega)
  let e0 := Stage2.mapV 3 (Int.castRingHom ℤ_[7]) e0Z
  let b : Fin d → Stage2.V 3 ℤ_[7] := fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (bZ s)
  let xQ := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
  let yQ := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
  let xQ5 : Fin d → ModSer5 := quotOne - quotW + ((lam - 1 : ℤ) : ModSer5) • va5
  let yQ5 : Fin d → ModSer5 := quotW - (lam : ModSer5) • va5
  have hPw_eq : toModSer5 ∘ Pw = pw5 := funext hPw
  have hVA_eq : toModSer5 ∘ vA = va5 := funext hVA_ms5
  have hqOne : toModSer5 ∘ (quotOne : Fin d → PowerSeries ℤ_[7]) = (quotOne : Fin d → ModSer5) := by
    funext i; simp only [Function.comp, quotOne, quotConst]; split_ifs <;> simp
  have hqW : toModSer5 ∘ (quotW : Fin d → PowerSeries ℤ_[7]) = (quotW : Fin d → ModSer5) := by
    funext i; simp only [Function.comp, quotW]; split_ifs <;> simp
  have hxQ_eq : toModSer5 ∘ xQ = xQ5 := by
    funext i
    change toModSer5 ((quotOne : Fin d → PowerSeries ℤ_[7]) i - (quotW : Fin d → PowerSeries ℤ_[7]) i +
      PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) * vA i) = _
    rw [map_add, map_sub, map_mul, toModSer5_C_int, hVA_ms5 i]
    have h1 := congrFun hqOne i; have h2 := congrFun hqW i
    change toModSer5 ((quotOne : Fin d → PowerSeries ℤ_[7]) i) = _ at h1
    change toModSer5 ((quotW : Fin d → PowerSeries ℤ_[7]) i) = _ at h2
    rw [h1, h2]; rfl
  have hyQ_eq : toModSer5 ∘ yQ = yQ5 := by
    funext i
    change toModSer5 ((quotW : Fin d → PowerSeries ℤ_[7]) i - PowerSeries.C (lam : ℤ_[7]) * vA i) = _
    rw [map_sub, map_mul, toModSer5_C_int, hVA_ms5 i]
    have h2 := congrFun hqW i; change toModSer5 ((quotW : Fin d → PowerSeries ℤ_[7]) i) = _ at h2
    rw [h2]; rfl
  let rhs : Fin d → PowerSeries ℤ_[7] := fun i => -evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C e0) xQ yQ vA i
  have hM_eq : ∀ i j, toModSer5 (chowEvalMat lam Pw vA b i j) = M5_lit i j := fun i j => by
    change toModSer5 (evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C (b j)) xQ yQ vA i) = M5_lit i j
    have h1 := congrFun (map_evalV3_quot toModSer5 Pw (Stage2.mapV 3 PowerSeries.C (b j)) xQ yQ vA) i
    rw [hPw_eq, hxQ_eq, hyQ_eq, hVA_eq, toModSer5_C_eval_v3] at h1; exact h1.trans (hM5_eq i j)
  have hrhs_eq : ∀ i, toModSer5 (rhs i) = rhs5_lit i := fun i => by
    change toModSer5 (-evalV3_quot Pw (Stage2.mapV 3 PowerSeries.C e0) xQ yQ vA i) = rhs5_lit i
    rw [map_neg]
    have h1 := congrFun (map_evalV3_quot toModSer5 Pw (Stage2.mapV 3 PowerSeries.C e0) xQ yQ vA) i
    rw [hPw_eq, hxQ_eq, hyQ_eq, hVA_eq, toModSer5_C_eval_v3] at h1
    exact (congrArg Neg.neg h1).trans (hrhs5_eq i)
  rcases toModSer5_solveMatPS_of_mulVec (chowEvalMat lam Pw vA b) rhs M5_lit rhs5_lit beta5 hM_eq hrhs_eq hM_det5 hM_sol5 with
    ⟨hM_det, hbeta⟩
  let fA := chowMovingF lam Pw vA e0 b hM_det
  have hfA_ms5 : ∀ e, toModSer5 (fA e) = fA5 e := fun e => by
    rw [← hfA5 e]
    change toModSer5 ((Stage2.mapV 3 PowerSeries.C e0 + ∑ s : Fin d, solveMatPS _ hM_det rhs s • Stage2.mapV 3 PowerSeries.C (b s)) e) = _
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul,
      Stage2.mapV, e0, b, eq_intCast, toModSer5_C_int, hbeta]
  have hq0_mod7 : Stage2.mapV 3 PadicInt.toZMod (Stage2.mapV 3 PowerSeries.constantCoeff fA) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v => Stage2.evalV 3 v (1 : ZMod 7) 0 0) h0
    rw [Stage2.evalV_zero] at h1
    have hP0_ms5 : toModSer5 (Stage2.evalV 3 fA 1 0 0) = fA_P05 := by
      rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA = fA5 from funext hfA_ms5, map_one, map_zero, hfA_P05_eq]
    have h2 : Stage2.evalV 3 (Stage2.mapV 3 PadicInt.toZMod (Stage2.mapV 3 PowerSeries.constantCoeff fA)) 1 0 0 =
        mod5To7 fA_P05.c0 := by
      rw [← toZMod_cc_of_ms5 hP0_ms5, Stage2.mapV_evalV, Stage2.mapV_evalV]
      simp only [map_one, map_zero]
    rw [h2] at h1; exact hfA_P0_u h1
  have hroots : ∀ j : Fin 3, ∃ (m0 : ℤ_[7])
      (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA) (B3 j)) = 0)
      (h1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA) (B3 j)))) ≠ 0),
      PadicInt.toZModPow 4 m0 = (m4 j : ZMod (7 ^ 4)) ∧
      toModSer5 (henselRootPSFrom 3 fA (B3 j) m0 h0 h1) = s5 j ∧
      ∀ mm : ℤ_[7], mod5To4 (PadicInt.toZModPow 5 (m0 + mm * evalPS (7 * mm) (dvd_mul_right 7 mm)
        (henselRootPSFromTilde 3 fA (B3 j) m0 h0 h1))) =
        mod5To4 (henselM5 (m4 j) (s5 j) (PadicInt.toZModPow 5 mm)) := fun j =>
    certify_hensel_root fA fA5 hfA_ms5 (B3 j) (m4 j) (s5 j) (hs5_0 j) (hg0 j) (hg1 j) (hm4_ev j) (hvan5 j)
  choose m0 h0 h1 hm4 hs5 hmod4 using hroots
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
  have hE_le :
      let ev := evalPS (7 * m) (dvd_mul_right 7 m)
      let φQ := algebraMap ℤ_[7] ℚ_[7]
      let xQ' := quotOne - quotW + PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) • vA
      let yQ' := quotW - PowerSeries.C (lam : ℤ_[7]) • vA
      ∀ (f : Stage2.V 3 ℤ_[7]) (hfQ : Stage2.mapV 3 φQ f ≠ 0),
        evalV3_quot (ev ∘ Pw) f (ev ∘ xQ') (ev ∘ yQ') (ev ∘ vA) = 0 →
        E ≤ Stage2.divHom 3 (Stage2.mapV 3 φQ f) hfQ := by
    intro ev φQ xQ' yQ' f hfQ hf_van
    have hdiscQ : (quotMulMat (fun i => φQ (ev (Pw i))) (quotDeriv (fun i => φQ (ev (Pw i))))).det ≠ 0 := by
      have hdetQ : (quotMulMat (fun i => φQ (ev (Pw i))) (quotDeriv (fun i => φQ (ev (Pw i))))).det =
          φQ (quotMulMat (ev ∘ Pw) (quotDeriv (ev ∘ Pw))).det := by
        have hm := map_quotMulMat φQ (ev ∘ Pw) (quotDeriv (ev ∘ Pw))
        have hder2 : φQ ∘ quotDeriv (ev ∘ Pw) = quotDeriv (fun i => φQ (ev (Pw i))) := by
          funext i; simp only [Function.comp, quotDeriv]; split_ifs <;> simp
        rw [hder2] at hm
        change (quotMulMat (φQ ∘ ev ∘ Pw) (quotDeriv (fun i => φQ (ev (Pw i))))).det = _
        rw [← hm]; change (φQ.mapMatrix _).det = _; exact (RingHom.map_det φQ (quotMulMat (ev ∘ Pw) (quotDeriv (ev ∘ Pw)))).symm
      rw [hdetQ]; exact fun h0 => (hVA_m m).1 (PadicInt.coe_eq_zero.mp h0)
    have hvAQ : quotMul (fun i => φQ (ev (Pw i))) (quotDeriv (fun i => φQ (ev (Pw i)))) (fun i => φQ (ev (vA i))) =
        (fun i => φQ (ev (Qv i))) := by
      have hder2 : φQ ∘ quotDeriv (ev ∘ Pw) = quotDeriv (fun i => φQ (ev (Pw i))) := by
        funext i; simp only [Function.comp, quotDeriv]; split_ifs <;> simp
      have h1 := map_quotMul φQ (ev ∘ Pw) (quotDeriv (ev ∘ Pw)) (ev ∘ vA)
      rw [hder2] at h1
      exact h1.symm.trans (by funext i; exact congrArg φQ (congrFun (hVA_m m).2 i))
    have hf_vanQ : evalV3_quot (fun i => φQ (ev (Pw i))) (Stage2.mapV 3 φQ f)
        (quotOne - quotW + ((lam - 1 : ℤ) : ℚ_[7]) • (fun i => φQ (ev (vA i))))
        (quotW - (lam : ℚ_[7]) • (fun i => φQ (ev (vA i)))) (fun i => φQ (ev (vA i))) = 0 := by
      have hx : φQ ∘ (ev ∘ xQ') = quotOne - quotW + ((lam - 1 : ℤ) : ℚ_[7]) • (fun i => φQ (ev (vA i))) := by
        funext i
        change φQ (ev ((quotOne : Fin d → PowerSeries ℤ_[7]) i - (quotW : Fin d → PowerSeries ℤ_[7]) i +
          PowerSeries.C ((lam - 1 : ℤ) : ℤ_[7]) * vA i)) = _
        simp only [map_add, map_sub, map_mul, map_intCast, quotOne, quotConst, quotW,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
      have hy : φQ ∘ (ev ∘ yQ') = quotW - (lam : ℚ_[7]) • (fun i => φQ (ev (vA i))) := by
        funext i
        change φQ (ev ((quotW : Fin d → PowerSeries ℤ_[7]) i - PowerSeries.C (lam : ℤ_[7]) * vA i)) = _
        simp only [map_sub, map_mul, map_intCast, quotW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      have h1 := map_evalV3_quot φQ (ev ∘ Pw) f (ev ∘ xQ') (ev ∘ yQ') (ev ∘ vA)
      rw [hx, hy] at h1
      exact h1.symm.trans (by funext i; rw [congrFun hf_van i]; simp)
    exact chow_le_divHom_v3 hd2 E denW chowW hE lam _ _ _ hchow_poly hdiscQ hvAQ (Stage2.mapV 3 φQ f) hfQ hf_vanQ
  rcases chow_moving_v3_at hd9 lam R_eff hR_deg e0 b he0_R hb_R Pw vA hM_det B3 hB3_inj m0 hq0_mod7 h0 h1
    m E hE.deg hE_le hR_disj_E hR_disj_B hE_disj_B with ⟨hfAmQ, hdiv_eq⟩
  let fAm := Stage2.mapV 3 (evalPS (7 * m) (dvd_mul_right 7 m)) fA
  let fAmQ := Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) fAm
  let mB : Fin 3 → ℤ_[7] := fun j => m0 j + m * evalPS (7 * m) (dvd_mul_right 7 m)
    (henselRootPSFromTilde 3 fA (B3 j) (m0 j) (h0 j) (h1 j))
  let fQ_PS : PowerSeries ℤ_[7] := Stage2.evalV 3 fA (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS
  let fP0_PS : PowerSeries ℤ_[7] := Stage2.evalV 3 fA 1 0 0
  have hfQ_ms5 : toModSer5 fQ_PS = hfA_Q5 := by
    rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
    dsimp only [fQ_PS]; rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA = fA5 from funext hfA_ms5, hx, hy, hz, hfA_Q5_eq]
  have hfP0_ms5 : toModSer5 fP0_PS = fA_P05 := by
    dsimp only [fP0_PS]; rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA = fA5 from funext hfA_ms5, map_one, map_zero, hfA_P05_eq]
  let fQm : ℤ_[7] := evalPS (7 * m) (dvd_mul_right 7 m) fQ_PS
  let fP0m : ℤ_[7] := evalPS (7 * m) (dvd_mul_right 7 m) fP0_PS
  have hfQm_eq : Stage2.evalV 3 fAmQ (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 = (fQm : ℚ_[7]) := by
    rw [evalV_mapV_Q7_evalPS, evalV_evalPS_disk]
  have hfP0m_eq : Stage2.evalV 3 fAmQ 1 0 0 = (fP0m : ℚ_[7]) := by
    have h := evalV_mapV_Q7_evalPS fA m 1 0 0
    simp only [PadicInt.coe_one, PadicInt.coe_zero] at h
    rw [h, evalV_evalPS_P0]
  have hfQm_u : PadicInt.toZMod fQm ≠ 0 := by rw [toZMod_evalPS_of_ms5 hfQ_ms5 m]; exact hfA_Q_u
  have hfP0m_u : PadicInt.toZMod fP0m ≠ 0 := by rw [toZMod_evalPS_of_ms5 hfP0_ms5 m]; exact hfA_P0_u
  have hfQm_ne : Stage2.evalV 3 fAmQ (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0 := by
    rw [hfQm_eq]; exact coe_evalPS_ne_of_ms5 hfQ_ms5 hfA_Q_u m
  have hfP0m_ne : Stage2.evalV 3 fAmQ 1 0 0 ≠ 0 := by
    rw [hfP0m_eq]; exact coe_evalPS_ne_of_ms5 hfP0_ms5 hfA_P0_u m
  rcases h7LocQ7_ptDiv0_moving_cubic Q m E hE.deg fAmQ hfAmQ rlines fix B3 mB hdeg_sum hdiv_eq
    hfix_Q hfix_0 hB3_Q hB3_0 hfQm_ne hfP0m_ne with ⟨hd, hv⟩
  rw [hfQm_eq, hfP0m_eq] at hv
  exact ⟨fQm, fP0m, mB, hfQm_u, hfP0m_u,
    by rw [toZModPow5_evalPS_seven_mul, hfQ_ms5],
    by rw [toZModPow5_evalPS_seven_mul, hfP0_ms5],
    fun j => hmod4 j m, hd, hv⟩

lemma disjoint_R_eff_E (rlines : List (Fin 4)) (fix : List (Disk11 × ℤ)) (E : Stage2.Div ℚ_[7])
    (hrl : ∀ l ∈ rlines, Disjoint (RLineF ℚ_[7] l).support E.support)
    (hfx : ∀ bk ∈ fix, Stage2.ptPlace (diskParamPt bk.1 0) ∉ E.support) :
    Disjoint ((rlines.map (RLineF ℚ_[7])).sum +
      (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support E.support := by
  have hd_rl : ∀ L : List (Fin 4), (∀ l ∈ L, Disjoint (RLineF ℚ_[7] l).support E.support) →
      Disjoint (L.map (RLineF ℚ_[7])).sum.support E.support := fun L hL => by
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr
        ⟨hL a List.mem_cons_self, ih fun l hl => hL l (List.mem_cons_of_mem a hl)⟩)
  have hd_fx : ∀ L : List (Disk11 × ℤ), (∀ bk ∈ L, Stage2.ptPlace (diskParamPt bk.1 0) ∉ E.support) →
      Disjoint (L.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum.support E.support := fun L hL => by
    induction L with
    | nil => simp
    | cons bk t ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨?_, ih fun x hx => hL x (List.mem_cons_of_mem bk hx)⟩)
      rw [Finset.disjoint_left]; intro pl hpl hE
      have h1 := Finset.mem_singleton.mp (Finsupp.support_single_subset (support_zsmul_subset _ _ hpl))
      exact hL bk List.mem_cons_self (h1 ▸ hE)
  exact Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨hd_rl rlines hrl, hd_fx fix hfx⟩)

lemma notMem_R_eff_pt (rlines : List (Fin 4)) (fix : List (Disk11 × ℤ)) (B : Disk11) (m' : ℤ_[7])
    (hB : ∀ bk ∈ fix, bk.1 ≠ B) :
    Stage2.ptPlace (diskParamPt B m') ∉ ((rlines.map (RLineF ℚ_[7])).sum +
      (fix.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) 1)).sum).support := by
  intro hmem
  rcases Finset.mem_union.mp (Finsupp.support_add hmem) with hr | hf
  · have hrl0 : ∀ L : List (Fin 4), Stage2.ptPlace (diskParamPt B m') ∉ (L.map (RLineF ℚ_[7])).sum.support := fun L => by
      induction L with
      | nil => simp
      | cons a t ih =>
        intro hm; rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
        · exact ptPlace_notMem_RLineQ7 B m' a h1
        · exact ih h2
    exact hrl0 rlines hr
  · have hfx0 : ∀ L : List (Disk11 × ℤ), (∀ bk ∈ L, bk.1 ≠ B) →
        Stage2.ptPlace (diskParamPt B m') ∉ (L.map (fun (bk : Disk11 × ℤ) => bk.2 • Finsupp.single (Stage2.ptPlace (diskParamPt bk.1 0)) (1 : ℤ))).sum.support := fun L hL => by
      induction L with
      | nil => simp
      | cons bk t ih =>
        intro hm; rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
        · have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset (support_zsmul_subset _ _ h1))
          exact hL bk List.mem_cons_self (ptPlace_diskParamPt_inj heq).1.symm
        · exact ih (fun x hx => hL x (List.mem_cons_of_mem bk hx)) h2
    exact hfx0 fix hB hf

end BdmtvSplitCartan13.Stage4

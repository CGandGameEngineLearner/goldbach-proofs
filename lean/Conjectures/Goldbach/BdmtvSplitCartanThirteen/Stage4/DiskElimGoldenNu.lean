import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimGoldenLines

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4: Unified 33-Pair Third-Kind Differentials `nuWBasisPS` and `h7TinyW5`

Proves the unified integral power series `nuWBasisPS k Q` for all 33 pairs `(k : Fin 3, Q : Disk11)`,
including the 6 pole-cancelled pairs (`Q = P0` for `k = 0,1,2` and `(0,P1), (1,P2), (2,P4)`),
its `ModSerN 4` truncation `nuWBasis4`, and the computable mod-`7^5` readout
`toZModPow5_h7LocQ7_tiny_WBasis`.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology

/-! ## Section 4: Unified 33-Pair `nuWBasisPS k Q` and Computable `h7TinyW5` -/

/-- Computable mod-`7^5` integral of a `ModSerN 4` at `m : ZMod (7^5)`. -/
def intModSerN4 (s : ModSerN 4) (m : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  7 * s.coeff ⟨0, by omega⟩ * m + 8428 * s.coeff ⟨1, by omega⟩ * m ^ 2 +
  11319 * s.coeff ⟨2, by omega⟩ * m ^ 3 + 4802 * s.coeff ⟨3, by omega⟩ * m ^ 4

theorem toZModPow5_intPS_eq_intModSerN4 (f : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    PadicInt.toZModPow 5 (intPS f m) = intModSerN4 (toModSerN 4 f) (PadicInt.toZModPow 5 m) :=
  toZModPow5_intPS f m

/-- Pullback of golden line `goldLine l` to `PowerSeries ℤ_[7]` on disk `Q`. -/
noncomputable def goldLinePS (l : Fin 4) (Q : Disk11) : PowerSeries ℤ_[7] :=
  let S := diskSpec Q
  match l with
  | 0 => S.yPS + 3 * S.zPS
  | 1 => S.xPS - 3 * S.zPS
  | 2 => S.xPS - S.yPS + S.zPS
  | 3 => S.xPS + S.yPS - 2 * S.zPS

lemma goldLinePS_eq_evalV_PS (l : Fin 4) (Q : Disk11) :
    goldLinePS l Q = evalV_PS 1 (goldLine (R := ℤ_[7]) l) Q := by
  have hm : ∀ (a b c : ℤ_[7]),
      evalV_PS 1 (Stage2.linFormV1 a b c) Q =
        PowerSeries.C a * (diskSpec Q).xPS + PowerSeries.C b * (diskSpec Q).yPS +
        PowerSeries.C c * (diskSpec Q).zPS := fun a b c => by
    unfold evalV_PS
    have hmap : Stage2.mapV 1 PowerSeries.C (Stage2.linFormV1 a b c) =
        Stage2.linFormV1 (PowerSeries.C a) (PowerSeries.C b) (PowerSeries.C c) := by
      simp [Stage2.linFormV1, Stage2.mapV_add, Stage2.mapV_smul, Stage2.mapV_monToV]
    rw [hmap, Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskSpec Q).qfPoly_PS]
  match l with
  | 0 => rw [goldLine_eq 0, hm]; simp [goldLinePS, map_ofNat]
  | 1 => rw [goldLine_eq 1, hm]; simp [goldLinePS, map_ofNat]; ring
  | 2 => rw [goldLine_eq 2, hm]; simp [goldLinePS]; ring
  | 3 => rw [goldLine_eq 3, hm]; simp [goldLinePS, map_ofNat]; ring

lemma goldLinePS_unit (l : Fin 4) (Q : Disk11)
    (hQ : Q ≠ goldBaseDisk l) :
    PadicInt.toZMod (PowerSeries.constantCoeff (goldLinePS l Q)) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
  have hx : PadicInt.toZModPow 5 (PowerSeries.coeff 0 (diskSpec Q).xPS) = (diskX5 Q).c0 :=
    congrArg ModSer5.c0 (toModSer5_coords Q).1
  have hy : PadicInt.toZModPow 5 (PowerSeries.coeff 0 (diskSpec Q).yPS) = (diskY5 Q).c0 :=
    congrArg ModSer5.c0 (toModSer5_coords Q).2.1
  have hz : PadicInt.toZModPow 5 (PowerSeries.coeff 0 (diskSpec Q).zPS) = (diskZ5 Q).c0 :=
    congrArg ModSer5.c0 (toModSer5_coords Q).2.2
  have h2 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 0 (2 * f) = 2 * PowerSeries.coeff 0 f := fun f => by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
  have h3 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 0 (3 * f) = 3 * PowerSeries.coeff 0 f := fun f => by
    rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
  fin_cases l <;>
    (simp only [goldLinePS, map_add, map_sub, h2, h3, map_mul, map_ofNat, hx, hy, hz];
     cases Q <;> first | exact absurd rfl hQ | decide)

/-- Exact `ModSerN 8` implicit coordinates on `P0, P1, P2, P4`. -/
def w8_P0 : ModSerN 8 := ⟨![0, 0, 1, 16806, 3, 16799, 23, 16735]⟩
def w8_P1 : ModSerN 8 := ⟨![0, 0, 16806, 3, 2, 16796, 1, 37]⟩
def w8_P2 : ModSerN 8 := ⟨![0, 16806, 16805, 16800, 16774, 16639, 15880, 11478]⟩
def w8_P4 : ModSerN 8 := ⟨![1, 2, 1, 0, 2, 5, 16, 47]⟩

lemma toModSerN8_implicitPS_P0 : toModSerN 8 (diskSpec .P0).implicitPS = w8_P0 :=
  toModSerN_implicitPS_eq (by omega) (diskSpec .P0) w8_P0 (by simp [diskSpec, DiskSpec.w0, w8_P0])
    (by simp [diskSpec]; apply ModSerN.ext; funext i; fin_cases i <;> decide +kernel)

lemma toModSerN8_implicitPS_P1 : toModSerN 8 (diskSpec .P1).implicitPS = w8_P1 :=
  toModSerN_implicitPS_eq (by omega) (diskSpec .P1) w8_P1 (by simp [diskSpec, DiskSpec.w0, w8_P1])
    (by simp [diskSpec]; apply ModSerN.ext; funext i; fin_cases i <;> decide +kernel)

lemma toModSerN8_implicitPS_P2 : toModSerN 8 (diskSpec .P2).implicitPS = w8_P2 :=
  toModSerN_implicitPS_eq (by omega) (diskSpec .P2) w8_P2 (by simp [diskSpec, DiskSpec.w0, w8_P2])
    (by simp [diskSpec]; apply ModSerN.ext; funext i; fin_cases i <;> decide +kernel)

lemma toModSerN8_implicitPS_P4 : toModSerN 8 (diskSpec .P4).implicitPS = w8_P4 :=
  toModSerN_implicitPS_eq (by omega) (diskSpec .P4) w8_P4 (by simp [diskSpec, DiskSpec.w0, w8_P4])
    (by simp [diskSpec]; apply ModSerN.ext; funext i; fin_cases i <;> decide +kernel)

private lemma coeff_P0_z2_unit :
    PadicInt.toZMod (PowerSeries.constantCoeff (psDivX (psDivX (diskSpec .P0).zPS))) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, psDivX, psDivX, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    coeff_P0_zPS.2.2, map_one]; decide

private lemma coeff_P0_L0_divX_unit :
    PadicInt.toZMod (PowerSeries.constantCoeff (psDivX (goldLinePS 0 .P0))) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, psDivX, PowerSeries.coeff_mk, goldLinePS,
    show (diskSpec .P0).yPS = PowerSeries.X from by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW],
    map_add, PowerSeries.coeff_X, ← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul,
    coeff_P0_zPS.2.1]; simp

private lemma coeff_P0_ymz_divX_unit :
    PadicInt.toZMod (PowerSeries.constantCoeff (psDivX ((diskSpec .P0).yPS - (diskSpec .P0).zPS))) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, psDivX, PowerSeries.coeff_mk,
    show (diskSpec .P0).yPS = PowerSeries.X from by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW],
    map_sub, PowerSeries.coeff_X, coeff_P0_zPS.2.1]; simp

private lemma coeff_P1_M1_divX_unit :
    PadicInt.toZMod (PowerSeries.constantCoeff (psDivX (goldLinePS 1 .P1))) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega), psDivX, PowerSeries.coeff_mk]
  have h1 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (diskSpec .P1).xPS) = (w8_P1.coeff ⟨1, by omega⟩) := by
    have h := congrArg (fun s : ModSerN 8 => s.coeff ⟨1, by omega⟩) toModSerN8_implicitPS_P1
    simpa [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW, toModSerN] using h
  have hz : (diskSpec .P1).zPS = PowerSeries.X := by simp [diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW]
  rw [goldLinePS, hz, zero_add, map_sub, ← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  simp only [↓reduceIte, map_sub, map_mul, map_ofNat, map_one, h1]; decide

private lemma coeff_P2_M2_divX_unit :
    PadicInt.toZMod (PowerSeries.constantCoeff (psDivX (goldLinePS 2 .P2))) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega), psDivX, PowerSeries.coeff_mk]
  have hx : (diskSpec .P2).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
  have hy : (diskSpec .P2).yPS = 1 + PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
  have hz1 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (diskSpec .P2).zPS) = (w8_P2.coeff ⟨1, by omega⟩) := by
    have h := congrArg (fun s : ModSerN 8 => s.coeff ⟨1, by omega⟩) toModSerN8_implicitPS_P2
    simpa [diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW, toModSerN] using h
  simp only [goldLinePS, hx, hy, zero_add, map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X,
    one_ne_zero, ↓reduceIte, map_zero, map_one, hz1]; decide

private lemma coeff_P4_M4_divX_unit :
    PadicInt.toZMod (PowerSeries.constantCoeff (psDivX (goldLinePS 3 .P4))) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega), psDivX, PowerSeries.coeff_mk]
  have hx : (diskSpec .P4).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
  have hy : (diskSpec .P4).yPS = 1 + PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
  have hz1 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (diskSpec .P4).zPS) = (w8_P4.coeff ⟨1, by omega⟩) := by
    have h := congrArg (fun s : ModSerN 8 => s.coeff ⟨1, by omega⟩) toModSerN8_implicitPS_P4
    simpa [diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW, toModSerN] using h
  rw [goldLinePS, hx, hy, zero_add, map_sub, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
    ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
  simp only [one_ne_zero, ↓reduceIte, map_sub, map_add, map_mul, map_ofNat, map_zero, map_one, hz1]; decide

private lemma coeff_P4_ymz_divX_unit :
    PadicInt.toZMod (PowerSeries.constantCoeff (psDivX ((diskSpec .P4).yPS - (diskSpec .P4).zPS))) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega), psDivX, PowerSeries.coeff_mk]
  have hy : (diskSpec .P4).yPS = 1 + PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
  have hz1 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (diskSpec .P4).zPS) = (w8_P4.coeff ⟨1, by omega⟩) := by
    have h := congrArg (fun s : ModSerN 8 => s.coeff ⟨1, by omega⟩) toModSerN8_implicitPS_P4
    simpa [diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW, toModSerN] using h
  simp only [hy, zero_add, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
    one_ne_zero, ↓reduceIte, map_one, hz1]; decide

/-- Unified integral power series `nuWBasisPS k Q` for ALL 33 pairs `(k : Fin 3, Q : Disk11)`. -/
noncomputable def nuWBasisPS (k : Fin 3) (Q : Disk11) : PowerSeries ℤ_[7] :=
  let S := diskSpec Q
  let u := PowerSeries.C S.sign * S.invDQPS
  if h0 : Q = .P0 then
    let z := (diskSpec .P0).zPS
    let z2 := psDivX (psDivX z)
    let aU := psDivX (goldLinePS 0 .P0)
    let bU := goldLinePS k.succ .P0
    let dlogPart := derivPS aU * psInv7 aU coeff_P0_L0_divX_unit -
      derivPS bU * psInv7 bU (goldLinePS_unit k.succ .P0 (by fin_cases k <;> decide))
    let nuPart := match k with
      | 0 => psDivX ((diskSpec .P0).yPS * (diskSpec .P0).invDQPS + z2 - (diskSpec .P0).invDQPS) *
          psInv7 z2 coeff_P0_z2_unit
      | 1 => psDivX (z2 - (diskSpec .P0).invDQPS) * psInv7 z2 coeff_P0_z2_unit
      | 2 =>
        let dt := psDivX ((diskSpec .P0).yPS - z)
        psDivX (dt - (1 - 3 * z + z ^ 2) * (diskSpec .P0).invDQPS) *
          psInv7 dt coeff_P0_ymz_divX_unit
    nuPart + dlogPart
  else if hk : Q = basisDisk k then
    let aU := goldLinePS 0 Q
    let dlogA := derivPS aU * psInv7 aU (goldLinePS_unit 0 Q h0)
    match k with
    | 0 =>
      let bU := psDivX (goldLinePS 1 .P1)
      psDivX ((1 - (diskSpec .P1).xPS) * (PowerSeries.C (diskSpec .P1).sign * (diskSpec .P1).invDQPS) - 1) +
        (dlogA - derivPS bU * psInv7 bU coeff_P1_M1_divX_unit)
    | 1 =>
      let bU := psDivX (goldLinePS 2 .P2)
      let z1 := psDivX (diskSpec .P2).zPS
      psDivX (-((diskSpec .P2).yPS * (PowerSeries.C (diskSpec .P2).sign * (diskSpec .P2).invDQPS)) - z1) *
        psInv7 z1 zPS_P2_divX_unit + (dlogA - derivPS bU * psInv7 bU coeff_P2_M2_divX_unit)
    | 2 =>
      let bU := psDivX (goldLinePS 3 .P4)
      let z := (diskSpec .P4).zPS
      let dt := psDivX ((diskSpec .P4).yPS - z)
      psDivX (-((1 - 3 * z + z ^ 2) * (PowerSeries.C (diskSpec .P4).sign * (diskSpec .P4).invDQPS)) - dt) *
        psInv7 dt coeff_P4_ymz_divX_unit + (dlogA - derivPS bU * psInv7 bU coeff_P4_M4_divX_unit)
  else
    let aU := goldLinePS 0 Q
    let bU := goldLinePS k.succ Q
    nuPullPS k Q ⟨h0, hk⟩ +
      (derivPS aU * psInv7 aU (goldLinePS_unit 0 Q h0) -
       derivPS bU * psInv7 bU (goldLinePS_unit k.succ Q (by fin_cases k <;> exact hk)))

private lemma ptLaurentEmb_dlog_goldRatio (k : Fin 3) (Q : Disk11) :
    let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
    ptLaurentEmb Q 0 (dlogRatio (uGoldRatioF ℚ_[7] k).val) * ψ ((diskSpec Q).omegaPullPS 2) =
      ψ (derivPS (goldLinePS 0 Q)) / ψ (goldLinePS 0 Q) -
      ψ (derivPS (goldLinePS k.succ Q)) / ψ (goldLinePS k.succ Q) := by
  intro ψ
  have hdl := ptLaurentEmb_dlogRatio Q 0 (uGoldRatioF ℚ_[7] k).ne_zero
  rw [shiftPS_zero] at hdl
  change ptLaurentEmb Q 0 (dlogRatio (uGoldRatioF ℚ_[7] k).val) * ψ ((diskSpec Q).omegaPullPS 2) =
    laurentDeriv (ptLaurentEmb Q 0 (uGoldRatioF ℚ_[7] k).val) / ptLaurentEmb Q 0 (uGoldRatioF ℚ_[7] k).val at hdl
  rw [hdl]
  have hL : ∀ l : Fin 4, ptLaurentEmb Q 0 (Stage2.toFuncField 1 (goldLine (R := ℚ_[7]) l)) =
      ψ (goldLinePS l Q) / ψ (diskSpec Q).zPS := fun l => by
    have hmap : goldLine (R := ℚ_[7]) l = Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (goldLine (R := ℤ_[7]) l) := by
      ext t; simp [goldLine, Stage2.mapV]
    rw [hmap, ptLaurentEmb_toFuncField_Z7, shiftPS_zero, shiftPS_zero, pow_one, goldLinePS_eq_evalV_PS]; rfl
  have hz_ne : ψ (diskSpec Q).zPS ≠ 0 := by simpa [ψ, shiftPS_zero] using disk_zPS_shift_Q7_ne_zero Q 0
  have hemb : ptLaurentEmb Q 0 (uGoldRatioF ℚ_[7] k).val =
      ψ (goldLinePS 0 Q) / ψ (goldLinePS k.succ Q) := by
    change ptLaurentEmb Q 0 (Stage2.toFuncField 1 (goldLine 0) / Stage2.toFuncField 1 (goldLine k.succ)) = _
    rw [map_div₀, hL 0, hL k.succ, div_div_div_cancel_right₀ hz_ne]
  have hne : ∀ l : Fin 4, ψ (goldLinePS l Q) ≠ 0 := fun l h0 => by
    have h1 := hL l; rw [h0, zero_div] at h1
    have hff := (ptLaurentEmb Q 0).injective (h1.trans (map_zero _).symm)
    exact goldLine_ne_zero l (Stage2.toFuncField_injective 1 (hff.trans (map_zero _).symm))
  have hder : ∀ f : PowerSeries ℤ_[7], laurentDeriv (ψ f) = ψ (derivPS f) := fun f => by
    change laurentDeriv (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) f)) = _
    rw [laurentDeriv_ofPS, psDeriv_map, psDeriv_eq_derivPS]; rfl
  have hA := hne 0; have hB := hne k.succ
  have hquot : laurentDeriv (ψ (goldLinePS 0 Q) / ψ (goldLinePS k.succ Q)) =
      (laurentDeriv (ψ (goldLinePS 0 Q)) * ψ (goldLinePS k.succ Q) -
       ψ (goldLinePS 0 Q) * laurentDeriv (ψ (goldLinePS k.succ Q))) / (ψ (goldLinePS k.succ Q)) ^ 2 := by
    have hm := congrArg laurentDeriv (div_mul_cancel₀ (ψ (goldLinePS 0 Q)) hB)
    rw [laurentDeriv_mul] at hm
    field_simp [hB] at hm ⊢; linear_combination hm
  rw [hemb, hquot, hder, hder]
  field_simp [hA, hB]

private lemma laurent_psi_X_ne_zero :
    ((HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))) PowerSeries.X ≠ 0 := by
  intro h0
  have hc := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff ((1 : ℕ) : ℤ)) h0
  rw [RingHom.comp_apply, PowerSeries.map_X, ofPS_coeff_nat, PowerSeries.coeff_X, HahnSeries.coeff_zero] at hc
  norm_num at hc

private lemma laurent_dlog_X_mul (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0) :
    let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
    ψ (derivPS (PowerSeries.X * u)) / ψ (PowerSeries.X * u) =
      (ψ PowerSeries.X)⁻¹ + ψ (derivPS u * psInv7 u hu) := by
  intro ψ
  have hX_ne : ψ PowerSeries.X ≠ 0 := laurent_psi_X_ne_zero
  have hinv : ψ u * ψ (psInv7 u hu) = 1 := by rw [← map_mul, psInv7_mul, map_one]
  have hu_ne : ψ u ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
  have hder : derivPS (PowerSeries.X * u) = u + PowerSeries.X * derivPS u := by
    ext n; simp only [derivPS, PowerSeries.coeff_mk, map_add]
    rw [coeff_succ_X_mul_ps]
    cases n with
    | zero => simp [coeff0_mul_ps, PowerSeries.coeff_X]
    | succ m =>
      rw [coeff_succ_X_mul_ps]; simp only [PowerSeries.coeff_mk]; push_cast; ring
  rw [hder, map_add, map_mul, map_mul, map_mul]
  field_simp [hX_ne, hu_ne]
  linear_combination -(ψ PowerSeries.X * ψ (derivPS u)) * hinv

private lemma laurent_dlog_unit (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0) :
    let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
    ψ (derivPS u) / ψ u = ψ (derivPS u * psInv7 u hu) := by
  intro ψ
  have hinv : ψ u * ψ (psInv7 u hu) = 1 := by rw [← map_mul, psInv7_mul, map_one]
  have hu_ne : ψ u ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
  rw [map_mul, div_eq_iff hu_ne, mul_assoc, mul_comm (ψ (psInv7 u hu)), hinv, mul_one]

/-- **Unified 33-Pair Third-Kind Differential Theorem for `WBasisQ7 k`**:
for EVERY `k : Fin 3`, EVERY disk `Q : Disk11`, and EVERY `m : ℤ_[7]`:
`h7LocQ7 (tinyDiv [(Q, m, 0)]) (WBasisQ7 k) = intPS (nuWBasisPS k Q) m + ∑ i, alphaBasis k i * intOmega Q i m`! -/
theorem h7LocQ7_tiny_WBasis_all (k : Fin 3) (Q : Disk11) (m : ℤ_[7]) :
    h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ (WBasisQ7 k) =
      intPS (nuWBasisPS k Q) m + ∑ i : Fin 3, alphaBasis k i * intOmega Q i m := by
  have hW_eq : WBasisQ7 k = ⟨(basisDiv0Q7 k).1 + Stage2.divFuncRaw (uGoldRatioF ℚ_[7] k),
      show Stage2.degDiv ((basisDiv0Q7 k).1 + Stage2.divFuncRaw (uGoldRatioF ℚ_[7] k)) = 0 by
        rw [map_add, (basisDiv0Q7 k).2, Stage2.degDiv_divFuncRaw, add_zero]⟩ :=
    Subtype.ext (WBasisQ7_eq_add_divFunc k)
  by_cases h0 : Q = .P0
  · subst h0
    rw [hW_eq]
    refine h7LocQ7_tiny_WBasis k .P0 ⟨by decide, by decide, by decide⟩ (uGoldRatioF ℚ_[7] k)
      (RLineF ℚ_[7] 0) (RLineF ℚ_[7] k.succ) (RLineF_nonneg 0) (RLineF_nonneg k.succ)
      (WBasisQ7_eq_add_divFunc k).symm
      (redDiv7_RLineQ7_disk_eq_zero 0 .P0) (redDiv7_RLineQ7_disk_eq_zero k.succ .P0)
      (nuWBasisPS k .P0) ?_ m
    let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
    change ptLaurentEmb .P0 0 (nuFunc k + dlogRatio (uGoldRatioF ℚ_[7] k).val) *
        ψ ((diskSpec .P0).omegaPullPS 2) = ψ (nuWBasisPS k .P0)
    rw [map_add, add_mul, ptLaurentEmb_dlog_goldRatio k .P0]
    have hL0_fac : goldLinePS 0 .P0 = PowerSeries.X * psDivX (goldLinePS 0 .P0) :=
      (X_mul_psDivX _ (by
        rw [goldLinePS, show (diskSpec .P0).yPS = PowerSeries.X from by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]]
        rw [map_add, PowerSeries.coeff_X, ← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul, coeff_P0_zPS.1]; simp)).symm
    have hdA : ψ (derivPS (goldLinePS 0 .P0)) / ψ (goldLinePS 0 .P0) =
        (ψ PowerSeries.X)⁻¹ + ψ (derivPS (psDivX (goldLinePS 0 .P0)) * psInv7 _ coeff_P0_L0_divX_unit) := by
      conv_lhs => rw [hL0_fac]
      exact laurent_dlog_X_mul _ coeff_P0_L0_divX_unit
    have hdB := laurent_dlog_unit (goldLinePS k.succ .P0) (goldLinePS_unit k.succ .P0 (by fin_cases k <;> decide))
    rw [hdA, hdB]
    have hX_ne : ψ PowerSeries.X ≠ 0 := laurent_psi_X_ne_zero
    have hdivX : ∀ g : PowerSeries ℤ_[7], PowerSeries.coeff 0 g = 0 → ψ g / ψ PowerSeries.X = ψ (psDivX g) := fun g hg => by
      rw [div_eq_iff hX_ne, ← map_mul, mul_comm (psDivX g), X_mul_psDivX g hg]
    have hx1 : (diskSpec .P0).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
    have hyX : (diskSpec .P0).yPS = PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
    have hs1 : (diskSpec .P0).sign = 1 := by simp [diskSpec, DiskSpec.sign]
    have hz_ne : ψ (diskSpec .P0).zPS ≠ 0 := by simpa [ψ, shiftPS_zero] using disk_zPS_shift_Q7_ne_zero .P0 0
    have hinv0 : PowerSeries.coeff 0 (diskSpec .P0).invDQPS = 1 := by
      have hm := congrArg (PowerSeries.coeff 0) (diskSpec .P0).invDQPS_mul
      rw [coeff0_mul_ps, PowerSeries.coeff_one] at hm
      have hd0 : PowerSeries.coeff 0 ((diskSpec .P0).dQImpPS (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        have hx0 := (diskSpec .P0).coeff0_coords.1; have hy0 := (diskSpec .P0).coeff0_coords.2.1
        have hz0 := (diskSpec .P0).coeff0_coords.2.2
        rw [PowerSeries.coeff_zero_eq_constantCoeff] at hx0 hy0 hz0
        change PowerSeries.constantCoeff (qfDz (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) = 1
        simp only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, hx0, hy0, hz0]; simp [diskSpec]
      rw [hd0] at hm; simpa using hm
    set z := (diskSpec .P0).zPS
    set z2 := psDivX (psDivX z)
    have hz_fac : z = PowerSeries.X ^ 2 * z2 := by
      have h1 := X_mul_psDivX z coeff_P0_zPS.1
      have h2 := X_mul_psDivX (psDivX z) (by simp only [psDivX, PowerSeries.coeff_mk, zero_add]; exact coeff_P0_zPS.2.1)
      rw [← h1, ← h2, sq, mul_assoc]
    have hz2_0 : PowerSeries.coeff 0 z2 = 1 := by
      simp only [z2, psDivX, PowerSeries.coeff_mk]; exact coeff_P0_zPS.2.2
    have hz2_inv : ψ z2 * ψ (psInv7 z2 coeff_P0_z2_unit) = 1 := by rw [← map_mul, psInv7_mul, map_one]
    have hz2_ne : ψ z2 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hz2_inv; exact zero_ne_one hz2_inv
    have hx_emb : ptLaurentEmb .P0 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) = 1 / ψ z := by
      have h := ptLaurentEmb_affX .P0 0; rw [shiftPS_zero, shiftPS_zero, hx1, map_one, map_one] at h; exact h
    have hy_emb : ptLaurentEmb .P0 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) = ψ PowerSeries.X / ψ z := by
      have h := ptLaurentEmb_affY .P0 0; rw [shiftPS_zero, shiftPS_zero, hyX] at h; exact h
    have hω2 : ψ ((diskSpec .P0).omegaPullPS 2) = ψ (diskSpec .P0).invDQPS * ψ z := by
      rw [← map_mul]; congr 1
      change PowerSeries.C (diskSpec .P0).sign * z * (diskSpec .P0).invDQPS = (diskSpec .P0).invDQPS * z
      rw [hs1, map_one, one_mul, mul_comm]
    fin_cases k
    · dsimp only
      have h0c : PowerSeries.coeff 0 ((diskSpec .P0).yPS * (diskSpec .P0).invDQPS + z2 - (diskSpec .P0).invDQPS) = 0 := by
        simp only [hyX, map_sub, map_add, coeff0_mul_ps, PowerSeries.coeff_X, zero_ne_one, ↓reduceIte,
          zero_mul, zero_add, hz2_0, hinv0, sub_self]
      have hnu_p : ptLaurentEmb .P0 0 (nuFunc 0) * ψ ((diskSpec .P0).omegaPullPS 2) + (ψ PowerSeries.X)⁻¹ =
          ψ (psDivX ((diskSpec .P0).yPS * (diskSpec .P0).invDQPS + z2 - (diskSpec .P0).invDQPS) * psInv7 z2 coeff_P0_z2_unit) := by
        rw [map_mul, ← hdivX _ h0c, eq_inv_of_mul_eq_one_right hz2_inv]
        dsimp only [nuFunc]; rw [map_mul, map_sub, hx_emb, hy_emb, hω2, hz_fac, map_mul, map_pow, hyX]
        simp only [map_sub, map_add, map_mul]
        field_simp [hX_ne, hz2_ne]; ring
      change ptLaurentEmb .P0 0 (nuFunc 0) * ψ ((diskSpec .P0).omegaPullPS 2) +
          ((ψ PowerSeries.X)⁻¹ +
            ψ (derivPS (psDivX (goldLinePS 0 .P0)) * psInv7 _ coeff_P0_L0_divX_unit) -
            ψ (derivPS (goldLinePS (Fin.succ 0) .P0) * psInv7 _ (goldLinePS_unit (Fin.succ 0) .P0 (by decide)))) =
          ψ (nuWBasisPS 0 .P0)
      simp only [nuWBasisPS, ↓reduceDIte, map_add, map_sub]; linear_combination hnu_p
    · dsimp only
      have h0c : PowerSeries.coeff 0 (z2 - (diskSpec .P0).invDQPS) = 0 := by
        rw [map_sub, hz2_0, hinv0, sub_self]
      have hnu_p : ptLaurentEmb .P0 0 (nuFunc 1) * ψ ((diskSpec .P0).omegaPullPS 2) + (ψ PowerSeries.X)⁻¹ =
          ψ (psDivX (z2 - (diskSpec .P0).invDQPS) * psInv7 z2 coeff_P0_z2_unit) := by
        rw [map_mul, ← hdivX _ h0c, eq_inv_of_mul_eq_one_right hz2_inv]
        dsimp only [nuFunc]; rw [map_neg, map_mul, hx_emb, hy_emb, hω2, hz_fac, map_mul, map_pow]
        simp only [map_sub]
        field_simp [hX_ne, hz2_ne]; ring
      change ptLaurentEmb .P0 0 (nuFunc 1) * ψ ((diskSpec .P0).omegaPullPS 2) +
          ((ψ PowerSeries.X)⁻¹ +
            ψ (derivPS (psDivX (goldLinePS 0 .P0)) * psInv7 _ coeff_P0_L0_divX_unit) -
            ψ (derivPS (goldLinePS (Fin.succ 1) .P0) * psInv7 _ (goldLinePS_unit (Fin.succ 1) .P0 (by decide)))) =
          ψ (nuWBasisPS 1 .P0)
      simp only [nuWBasisPS, ↓reduceDIte, map_add, map_sub]; linear_combination hnu_p
    · dsimp only
      set dt := psDivX ((diskSpec .P0).yPS - z)
      have hdt_fac : (diskSpec .P0).yPS - z = PowerSeries.X * dt :=
        (X_mul_psDivX _ (by rw [hyX, map_sub, PowerSeries.coeff_X, coeff_P0_zPS.1]; simp)).symm
      have hdt0 : PowerSeries.coeff 0 dt = 1 := by
        simp only [dt, psDivX, PowerSeries.coeff_mk, zero_add, hyX, map_sub, PowerSeries.coeff_X, ↓reduceIte]
        rw [show PowerSeries.coeff 1 z = 0 from coeff_P0_zPS.2.1, sub_zero]
      have hdt_inv : ψ dt * ψ (psInv7 dt coeff_P0_ymz_divX_unit) = 1 := by rw [← map_mul, psInv7_mul, map_one]
      have hdt_ne : ψ dt ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdt_inv; exact zero_ne_one hdt_inv
      have h0c : PowerSeries.coeff 0 (dt - (1 - 3 * z + z ^ 2) * (diskSpec .P0).invDQPS) = 0 := by
        rw [map_sub, hdt0, coeff0_mul_ps, hinv0, mul_one, map_add, map_sub, PowerSeries.coeff_one,
          ← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul, coeff_P0_zPS.1,
          sq, coeff0_mul_ps, coeff_P0_zPS.1]; simp
      have hnu_p : ptLaurentEmb .P0 0 (nuFunc 2) * ψ ((diskSpec .P0).omegaPullPS 2) + (ψ PowerSeries.X)⁻¹ =
          ψ (psDivX (dt - (1 - 3 * z + z ^ 2) * (diskSpec .P0).invDQPS) * psInv7 dt coeff_P0_ymz_divX_unit) := by
        rw [map_mul, ← hdivX _ h0c, eq_inv_of_mul_eq_one_right hdt_inv]
        dsimp only [nuFunc]
        rw [map_div₀, map_neg, map_add, map_sub, map_pow, map_mul, map_sub, map_one, map_ofNat, hx_emb, hy_emb, hω2]
        have hyz : ψ PowerSeries.X / ψ z - 1 = (ψ PowerSeries.X * ψ dt) / ψ z := by
          conv_lhs => rw [div_sub_one hz_ne, ← hyX, ← map_sub, hdt_fac, map_mul]
        rw [hyz]; simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
        field_simp [hX_ne, hz_ne, hdt_ne]; ring
      change ptLaurentEmb .P0 0 (nuFunc 2) * ψ ((diskSpec .P0).omegaPullPS 2) +
          ((ψ PowerSeries.X)⁻¹ +
            ψ (derivPS (psDivX (goldLinePS 0 .P0)) * psInv7 _ coeff_P0_L0_divX_unit) -
            ψ (derivPS (goldLinePS (Fin.succ 2) .P0) * psInv7 _ (goldLinePS_unit (Fin.succ 2) .P0 (by decide)))) =
          ψ (nuWBasisPS 2 .P0)
      simp only [nuWBasisPS, ↓reduceDIte, map_add, map_sub]; linear_combination hnu_p
  · by_cases hk : Q = basisDisk k
    · subst hk
      rw [hW_eq]
      have hQ_notV : basisDisk k ≠ .V0 ∧ basisDisk k ≠ .V1 ∧ basisDisk k ≠ .V2 := by
        fin_cases k <;> decide
      refine h7LocQ7_tiny_WBasis k (basisDisk k) hQ_notV (uGoldRatioF ℚ_[7] k)
        (RLineF ℚ_[7] 0) (RLineF ℚ_[7] k.succ) (RLineF_nonneg 0) (RLineF_nonneg k.succ)
        (WBasisQ7_eq_add_divFunc k).symm
        (redDiv7_RLineQ7_disk_eq_zero 0 _) (redDiv7_RLineQ7_disk_eq_zero k.succ _)
        (nuWBasisPS k (basisDisk k)) ?_ m
      let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
        (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
      change ptLaurentEmb (basisDisk k) 0 (nuFunc k + dlogRatio (uGoldRatioF ℚ_[7] k).val) *
          ψ ((diskSpec (basisDisk k)).omegaPullPS 2) = ψ (nuWBasisPS k (basisDisk k))
      rw [map_add, add_mul, ptLaurentEmb_dlog_goldRatio k (basisDisk k)]
      have hdA := laurent_dlog_unit (goldLinePS 0 (basisDisk k)) (goldLinePS_unit 0 (basisDisk k) h0)
      rw [hdA]
      have hX_ne : ψ PowerSeries.X ≠ 0 := laurent_psi_X_ne_zero
      have hdivX : ∀ g : PowerSeries ℤ_[7], PowerSeries.coeff 0 g = 0 → ψ g / ψ PowerSeries.X = ψ (psDivX g) := fun g hg => by
        rw [div_eq_iff hX_ne, ← map_mul, mul_comm (psDivX g), X_mul_psDivX g hg]
      match k with
      | 0 =>
        have hB_fac : goldLinePS 1 .P1 = PowerSeries.X * psDivX (goldLinePS 1 .P1) :=
          (X_mul_psDivX _ (by
            rw [goldLinePS, map_sub, (diskSpec .P1).coeff0_coords.1, ← map_ofNat PowerSeries.C 3,
              PowerSeries.coeff_C_mul, (diskSpec .P1).coeff0_coords.2.2]; simp [diskSpec])).symm
        have hdB : ψ (derivPS (goldLinePS 1 .P1)) / ψ (goldLinePS 1 .P1) =
            (ψ PowerSeries.X)⁻¹ + ψ (derivPS (psDivX (goldLinePS 1 .P1)) * psInv7 _ coeff_P1_M1_divX_unit) := by
          conv_lhs => rw [hB_fac]
          exact laurent_dlog_X_mul _ coeff_P1_M1_divX_unit
        dsimp only [basisDisk, Matrix.cons_val_zero]
        rw [show (0 : Fin 3).succ = 1 from rfl, hdB]
        have hy1 : (diskSpec .P1).yPS = 1 := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
        have hzX : (diskSpec .P1).zPS = PowerSeries.X := by simp [diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW]
        have hs1 : (diskSpec .P1).sign = 1 := by simp [diskSpec, DiskSpec.sign]
        have hinv0 : PowerSeries.coeff 0 (diskSpec .P1).invDQPS = 1 := by
          have hm := congrArg (PowerSeries.coeff 0) (diskSpec .P1).invDQPS_mul
          rw [coeff0_mul_ps, PowerSeries.coeff_one] at hm
          have hd0 : PowerSeries.coeff 0 ((diskSpec .P1).dQImpPS (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff]
            have hx0 := (diskSpec .P1).coeff0_coords.1; have hy0 := (diskSpec .P1).coeff0_coords.2.1
            have hz0 := (diskSpec .P1).coeff0_coords.2.2
            rw [PowerSeries.coeff_zero_eq_constantCoeff] at hx0 hy0 hz0
            change PowerSeries.constantCoeff (qfDx (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = 1
            simp only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat, hx0, hy0, hz0]; simp [diskSpec]
          rw [hd0] at hm; simpa using hm
        have hx_emb : ptLaurentEmb .P1 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) =
            ψ (diskSpec .P1).xPS / ψ PowerSeries.X := by
          have h := ptLaurentEmb_affX .P1 0; rw [shiftPS_zero, shiftPS_zero, hzX] at h; exact h
        have hy_emb : ptLaurentEmb .P1 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) =
            1 / ψ PowerSeries.X := by
          have h := ptLaurentEmb_affY .P1 0; rw [shiftPS_zero, shiftPS_zero, hy1, hzX, map_one, map_one] at h; exact h
        have hω2 : ψ ((diskSpec .P1).omegaPullPS 2) =
            ψ (PowerSeries.C (diskSpec .P1).sign * (diskSpec .P1).invDQPS) * ψ PowerSeries.X := by
          rw [← map_mul]; congr 1
          change PowerSeries.C (diskSpec .P1).sign * (diskSpec .P1).zPS * (diskSpec .P1).invDQPS = _
          rw [hzX, mul_right_comm]
        have h0c : PowerSeries.coeff 0 ((1 - (diskSpec .P1).xPS) *
            (PowerSeries.C (diskSpec .P1).sign * (diskSpec .P1).invDQPS) - 1) = 0 := by
          rw [map_sub, coeff0_mul_ps, map_sub, PowerSeries.coeff_one, (diskSpec .P1).coeff0_coords.1,
            PowerSeries.coeff_C_mul, hs1, hinv0]; simp [diskSpec]
        have hnu_p : ptLaurentEmb .P1 0 (nuFunc 0) * ψ ((diskSpec .P1).omegaPullPS 2) - (ψ PowerSeries.X)⁻¹ =
            ψ (psDivX ((1 - (diskSpec .P1).xPS) * (PowerSeries.C (diskSpec .P1).sign * (diskSpec .P1).invDQPS) - 1)) := by
          rw [← hdivX _ h0c]
          dsimp only [nuFunc]; rw [map_mul, map_sub, hx_emb, hy_emb, hω2]
          simp only [map_sub, map_mul, map_one]
          field_simp [hX_ne]
        have hne0 : ¬ (Disk11.P1 = .P0) := by decide
        have hbk : basisDisk 0 = .P1 := rfl
        simp only [nuWBasisPS, hne0, hbk, ↓reduceDIte, map_add, map_sub]
        linear_combination hnu_p
      | 1 =>
        have hB_fac : goldLinePS 2 .P2 = PowerSeries.X * psDivX (goldLinePS 2 .P2) :=
          (X_mul_psDivX _ (by
            rw [goldLinePS, map_add, map_sub, (diskSpec .P2).coeff0_coords.1,
              (diskSpec .P2).coeff0_coords.2.1, (diskSpec .P2).coeff0_coords.2.2]; simp [diskSpec])).symm
        have hdB : ψ (derivPS (goldLinePS 2 .P2)) / ψ (goldLinePS 2 .P2) =
            (ψ PowerSeries.X)⁻¹ + ψ (derivPS (psDivX (goldLinePS 2 .P2)) * psInv7 _ coeff_P2_M2_divX_unit) := by
          conv_lhs => rw [hB_fac]
          exact laurent_dlog_X_mul _ coeff_P2_M2_divX_unit
        dsimp only [basisDisk, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
        rw [show (1 : Fin 3).succ = 2 from rfl, hdB]
        set z1 := psDivX (diskSpec .P2).zPS
        have hz_fac : (diskSpec .P2).zPS = PowerSeries.X * z1 :=
          (X_mul_psDivX _ (by rw [(diskSpec .P2).coeff0_coords.2.2]; simp [diskSpec])).symm
        have hz1_inv : ψ z1 * ψ (psInv7 z1 zPS_P2_divX_unit) = 1 := by rw [← map_mul, psInv7_mul, map_one]
        have hz1_ne : ψ z1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hz1_inv; exact zero_ne_one hz1_inv
        have hz1_0 : PowerSeries.coeff 0 z1 = -1 := by
          have h := congrArg (PowerSeries.coeff 1) (diskSpec .P2).qfPoly_PS
          have hx1 : (diskSpec .P2).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
          have hy1 : (diskSpec .P2).yPS = 1 + PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
          have hz0 : PowerSeries.coeff 0 (diskSpec .P2).zPS = 0 := by rw [(diskSpec .P2).coeff0_coords.2.2]; simp [diskSpec]
          rw [hx1, hy1] at h; unfold qfPoly at h
          have h2 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (2 * f) = 2 * PowerSeries.coeff 1 f := fun f => by
            rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
          have h3 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (3 * f) = 3 * PowerSeries.coeff 1 f := fun f => by
            rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
          have hz2_0 : PowerSeries.coeff 0 ((diskSpec .P2).zPS ^ 2) = 0 := by rw [sq, coeff0_mul_ps, hz0, mul_zero]
          have hz2_1 : PowerSeries.coeff 1 ((diskSpec .P2).zPS ^ 2) = 0 := by rw [sq, coeff1_mul_ps, hz0]; ring
          have hz3_1 : PowerSeries.coeff 1 ((diskSpec .P2).zPS ^ 3) = 0 := by rw [pow_succ, coeff1_mul_ps, hz2_0, hz2_1, hz0]; ring
          have hz4_1 : PowerSeries.coeff 1 ((diskSpec .P2).zPS ^ 4) = 0 := by
            rw [pow_succ, coeff1_mul_ps, show PowerSeries.coeff 0 ((diskSpec .P2).zPS ^ 3) = 0 by rw [pow_succ, coeff0_mul_ps, hz0, mul_zero], hz3_1, hz0]; ring
          have h1X2 : PowerSeries.coeff 1 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) ^ 2) = 2 := by
            rw [sq, coeff1_mul_ps]; simp; norm_num
          have h1X3 : PowerSeries.coeff 1 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) ^ 3) = 3 := by
            rw [pow_succ, coeff1_mul_ps, sq, coeff0_mul_ps, coeff1_mul_ps]; simp; norm_num
          simp only [one_pow, one_mul, mul_one, mul_assoc, map_add, map_sub, map_zero, h2, h3] at h
          rw [h1X2, h1X3, hz2_1, hz3_1, hz4_1,
            show PowerSeries.coeff 1 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) * (diskSpec .P2).zPS ^ 2) = 0 by
              rw [coeff1_mul_ps, hz2_0, hz2_1]; ring,
            show PowerSeries.coeff 1 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) ^ 2 * (diskSpec .P2).zPS ^ 2) = 0 by
              rw [coeff1_mul_ps, hz2_0, hz2_1]; ring,
            show PowerSeries.coeff 1 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) * (diskSpec .P2).zPS ^ 3) = 0 by
              rw [coeff1_mul_ps, show PowerSeries.coeff 0 ((diskSpec .P2).zPS ^ 3) = 0 by rw [pow_succ, coeff0_mul_ps, hz0, mul_zero], hz3_1]; ring] at h
          dsimp only [z1, psDivX]; rw [PowerSeries.coeff_mk]; linear_combination h
        have hinv0 : PowerSeries.coeff 0 (diskSpec .P2).invDQPS = 1 := by
          have hm := congrArg (PowerSeries.coeff 0) (diskSpec .P2).invDQPS_mul
          rw [coeff0_mul_ps, PowerSeries.coeff_one] at hm
          have hd0 : PowerSeries.coeff 0 ((diskSpec .P2).dQImpPS (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff]
            have hx0 := (diskSpec .P2).coeff0_coords.1; have hy0 := (diskSpec .P2).coeff0_coords.2.1
            have hz0 := (diskSpec .P2).coeff0_coords.2.2
            rw [PowerSeries.coeff_zero_eq_constantCoeff] at hx0 hy0 hz0
            change PowerSeries.constantCoeff (qfDz (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = 1
            simp only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, hx0, hy0, hz0]; simp [diskSpec]
          rw [hd0] at hm; simpa using hm
        have hx1 : (diskSpec .P2).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
        have hs1 : (diskSpec .P2).sign = 1 := by simp [diskSpec, DiskSpec.sign]
        have hx_emb : ptLaurentEmb .P2 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) =
            1 / (ψ PowerSeries.X * ψ z1) := by
          have h := ptLaurentEmb_affX .P2 0
          rw [shiftPS_zero, shiftPS_zero, hx1, hz_fac, map_one, map_one, map_mul, map_mul] at h; exact h
        have hy_emb : ptLaurentEmb .P2 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) =
            ψ (diskSpec .P2).yPS / (ψ PowerSeries.X * ψ z1) := by
          have h := ptLaurentEmb_affY .P2 0
          rw [shiftPS_zero, shiftPS_zero, hz_fac, map_mul, map_mul] at h; exact h
        have hω2 : ψ ((diskSpec .P2).omegaPullPS 2) =
            ψ (PowerSeries.C (diskSpec .P2).sign * (diskSpec .P2).invDQPS) * (ψ PowerSeries.X * ψ z1) := by
          rw [← map_mul, ← map_mul]; congr 1
          change PowerSeries.C (diskSpec .P2).sign * (diskSpec .P2).zPS * (diskSpec .P2).invDQPS = _
          rw [hz_fac, mul_right_comm]
        have h0c : PowerSeries.coeff 0 (-((diskSpec .P2).yPS * (PowerSeries.C (diskSpec .P2).sign * (diskSpec .P2).invDQPS)) - z1) = 0 := by
          rw [map_sub, map_neg, coeff0_mul_ps, (diskSpec .P2).coeff0_coords.2.1, PowerSeries.coeff_C_mul, hs1, hinv0, hz1_0]
          simp [diskSpec]
        have hnu_p : ptLaurentEmb .P2 0 (nuFunc 1) * ψ ((diskSpec .P2).omegaPullPS 2) - (ψ PowerSeries.X)⁻¹ =
            ψ (psDivX (-((diskSpec .P2).yPS * (PowerSeries.C (diskSpec .P2).sign * (diskSpec .P2).invDQPS)) - z1) * psInv7 z1 zPS_P2_divX_unit) := by
          rw [map_mul, ← hdivX _ h0c, eq_inv_of_mul_eq_one_right hz1_inv]
          dsimp only [nuFunc]; rw [map_neg, map_mul, hx_emb, hy_emb, hω2]
          simp only [map_sub, map_neg, map_mul]
          field_simp [hX_ne, hz1_ne]
        have hne0 : ¬ (Disk11.P2 = .P0) := by decide
        have hbk : basisDisk 1 = .P2 := rfl
        simp only [nuWBasisPS, hne0, hbk, ↓reduceDIte, map_add, map_sub]
        linear_combination hnu_p
      | 2 =>
        have hB_fac : goldLinePS 3 .P4 = PowerSeries.X * psDivX (goldLinePS 3 .P4) :=
          (X_mul_psDivX _ (by
            rw [goldLinePS, map_sub, map_add, (diskSpec .P4).coeff0_coords.1,
              (diskSpec .P4).coeff0_coords.2.1, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul,
              (diskSpec .P4).coeff0_coords.2.2]; simp [diskSpec]; ring)).symm
        have hdB : ψ (derivPS (goldLinePS 3 .P4)) / ψ (goldLinePS 3 .P4) =
            (ψ PowerSeries.X)⁻¹ + ψ (derivPS (psDivX (goldLinePS 3 .P4)) * psInv7 _ coeff_P4_M4_divX_unit) := by
          conv_lhs => rw [hB_fac]
          exact laurent_dlog_X_mul _ coeff_P4_M4_divX_unit
        change ptLaurentEmb .P4 0 (nuFunc 2) * ψ ((diskSpec .P4).omegaPullPS 2) +
          (ψ (derivPS (goldLinePS 0 .P4) * psInv7 _ (goldLinePS_unit 0 .P4 (by decide))) -
           ψ (derivPS (goldLinePS 3 .P4)) / ψ (goldLinePS 3 .P4)) = ψ (nuWBasisPS 2 .P4)
        rw [hdB]
        set z := (diskSpec .P4).zPS
        set dt := psDivX ((diskSpec .P4).yPS - z)
        have hdt_fac : (diskSpec .P4).yPS - z = PowerSeries.X * dt :=
          (X_mul_psDivX _ (by rw [map_sub, (diskSpec .P4).coeff0_coords.2.1, (diskSpec .P4).coeff0_coords.2.2]; simp [diskSpec])).symm
        have hdt_inv : ψ dt * ψ (psInv7 dt coeff_P4_ymz_divX_unit) = 1 := by rw [← map_mul, psInv7_mul, map_one]
        have hdt_ne : ψ dt ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdt_inv; exact zero_ne_one hdt_inv
        have hz_ne : ψ z ≠ 0 := by simpa [ψ, z, shiftPS_zero] using disk_zPS_shift_Q7_ne_zero .P4 0
        have hx1 : (diskSpec .P4).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
        have hy1 : (diskSpec .P4).yPS = 1 + PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
        have hs1 : (diskSpec .P4).sign = 1 := by simp [diskSpec, DiskSpec.sign]
        have hz0 : PowerSeries.coeff 0 z = 1 := by rw [(diskSpec .P4).coeff0_coords.2.2]; simp [diskSpec]
        have hdt0 : PowerSeries.coeff 0 dt = -1 := by
          have hz1 : PowerSeries.coeff 1 z = 2 := by
            have h := congrArg (PowerSeries.coeff 1) (diskSpec .P4).qfPoly_PS
            rw [hx1, hy1] at h; unfold qfPoly at h
            have h2 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (2 * f) = 2 * PowerSeries.coeff 1 f := fun f => by
              rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
            have h3 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 1 (3 * f) = 3 * PowerSeries.coeff 1 f := fun f => by
              rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
            have hz2_0 : PowerSeries.coeff 0 (z ^ 2) = 1 := by rw [sq, coeff0_mul_ps, hz0, mul_one]
            have hz2_1 : PowerSeries.coeff 1 (z ^ 2) = 2 * PowerSeries.coeff 1 z := by rw [sq, coeff1_mul_ps, hz0]; ring
            have hz3_0 : PowerSeries.coeff 0 (z ^ 3) = 1 := by rw [pow_succ, coeff0_mul_ps, hz2_0, hz0, mul_one]
            have hz3_1 : PowerSeries.coeff 1 (z ^ 3) = 3 * PowerSeries.coeff 1 z := by rw [pow_succ, coeff1_mul_ps, hz2_0, hz2_1, hz0]; ring
            have hz4_1 : PowerSeries.coeff 1 (z ^ 4) = 4 * PowerSeries.coeff 1 z := by rw [pow_succ, coeff1_mul_ps, hz3_0, hz3_1, hz0]; ring
            have h1X0 : PowerSeries.coeff 0 (1 + (PowerSeries.X : PowerSeries ℤ_[7])) = 1 := by simp
            have h1X1 : PowerSeries.coeff 1 (1 + (PowerSeries.X : PowerSeries ℤ_[7])) = 1 := by simp
            have h1X2_0 : PowerSeries.coeff 0 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) ^ 2) = 1 := by rw [sq, coeff0_mul_ps, h1X0, mul_one]
            have h1X2_1 : PowerSeries.coeff 1 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) ^ 2) = 2 := by rw [sq, coeff1_mul_ps, h1X0, h1X1]; norm_num
            have h1X3_1 : PowerSeries.coeff 1 ((1 + (PowerSeries.X : PowerSeries ℤ_[7])) ^ 3) = 3 := by rw [pow_succ, coeff1_mul_ps, h1X2_0, h1X2_1, h1X0, h1X1]; norm_num
            simp only [one_pow, one_mul, mul_one, mul_assoc, map_add, map_sub, map_zero, h2, h3] at h
            rw [h1X2_1, h1X3_1, hz2_1, hz3_1, hz4_1,
              coeff1_mul_ps, h1X0, h1X1, hz2_0, hz2_1,
              coeff1_mul_ps, h1X2_0, h1X2_1, hz2_0, hz2_1,
              coeff1_mul_ps, h1X0, h1X1, hz3_0, hz3_1] at h
            linear_combination -h
          simp [dt, psDivX, hy1, hz1]; norm_num
        have hinv0 : PowerSeries.coeff 0 (diskSpec .P4).invDQPS = -1 := by
          have hm := congrArg (PowerSeries.coeff 0) (diskSpec .P4).invDQPS_mul
          rw [coeff0_mul_ps, PowerSeries.coeff_one] at hm
          have hd0 : PowerSeries.coeff 0 ((diskSpec .P4).dQImpPS (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) = -1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff]
            have hx0 := (diskSpec .P4).coeff0_coords.1; have hy0 := (diskSpec .P4).coeff0_coords.2.1
            have hz0' := (diskSpec .P4).coeff0_coords.2.2
            rw [PowerSeries.coeff_zero_eq_constantCoeff] at hx0 hy0 hz0'
            change PowerSeries.constantCoeff (qfDz (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) = -1
            simp only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, hx0, hy0, hz0']; simp [diskSpec]; norm_num
          rw [hd0] at hm; simp only [↓reduceIte] at hm; linear_combination -hm
        have h0c : PowerSeries.coeff 0 (-((1 - 3 * z + z ^ 2) * (PowerSeries.C (diskSpec .P4).sign * (diskSpec .P4).invDQPS)) - dt) = 0 := by
          rw [map_sub, map_neg, coeff0_mul_ps, PowerSeries.coeff_C_mul, hs1, hinv0, hdt0,
            map_add, map_sub, PowerSeries.coeff_one, ← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul,
            sq, coeff0_mul_ps, hz0]; norm_num
        have hx_emb : ptLaurentEmb .P4 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affX ℚ_[7])) = 1 / ψ z := by
          have h := ptLaurentEmb_affX .P4 0; rw [shiftPS_zero, shiftPS_zero, hx1, map_one, map_one] at h; exact h
        have hy_emb : ptLaurentEmb .P4 0 (Stage2.affToFuncField ℚ_[7] (Stage2.affY ℚ_[7])) = ψ (diskSpec .P4).yPS / ψ z := by
          have h := ptLaurentEmb_affY .P4 0; rw [shiftPS_zero, shiftPS_zero] at h; exact h
        have hω2 : ψ ((diskSpec .P4).omegaPullPS 2) =
            ψ (PowerSeries.C (diskSpec .P4).sign * (diskSpec .P4).invDQPS) * ψ z := by
          rw [← map_mul]; congr 1
          change PowerSeries.C (diskSpec .P4).sign * z * (diskSpec .P4).invDQPS = _
          rw [mul_right_comm]
        have hnu_p : ptLaurentEmb .P4 0 (nuFunc 2) * ψ ((diskSpec .P4).omegaPullPS 2) - (ψ PowerSeries.X)⁻¹ =
            ψ (psDivX (-((1 - 3 * z + z ^ 2) * (PowerSeries.C (diskSpec .P4).sign * (diskSpec .P4).invDQPS)) - dt) *
              psInv7 dt coeff_P4_ymz_divX_unit) := by
          rw [map_mul, ← hdivX _ h0c, eq_inv_of_mul_eq_one_right hdt_inv]
          dsimp only [nuFunc]
          rw [map_div₀, map_neg, map_add, map_sub, map_pow, map_mul, map_sub, map_one, map_ofNat, hx_emb, hy_emb, hω2]
          have hyz : ψ (diskSpec .P4).yPS / ψ z - 1 = (ψ PowerSeries.X * ψ dt) / ψ z := by
            rw [div_sub_one hz_ne, ← map_sub, hdt_fac, map_mul]
          rw [hyz]; simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_one, map_ofNat]
          field_simp [hX_ne, hz_ne, hdt_ne]
        have hne0 : ¬ (Disk11.P4 = .P0) := by decide
        have hbk : basisDisk 2 = .P4 := rfl
        simp only [nuWBasisPS, hne0, hbk, ↓reduceDIte, map_add, map_sub]
        linear_combination hnu_p
    · -- Non-pole case (27 pairs): `Q ≠ P0 ∧ Q ≠ basisDisk k`!
      have hQ : Q ≠ .P0 ∧ Q ≠ basisDisk k := ⟨h0, hk⟩
      have hnot_sup : ∀ (l : Fin 4) (n : ℤ_[7]), Stage2.ptPlace (diskParamPt Q n) ∉ (RLineF ℚ_[7] l).support := fun l n hmem => by
        have hle : Finsupp.single (Stage2.ptPlace (diskParamPt Q n)) (1 : ℤ) ≤ RLineF ℚ_[7] l := fun v => by
          by_cases hv : v = Stage2.ptPlace (diskParamPt Q n)
          · subst hv
            have hnn : 0 ≤ (RLineF ℚ_[7] l) (Stage2.ptPlace (diskParamPt Q n)) := RLineF_nonneg (F := ℚ_[7]) l _
            have hnz := Finsupp.mem_support_iff.mp hmem
            simp only [Finsupp.single_eq_same]; omega
          · simp [Ne.symm hv]; exact RLineF_nonneg l v
        have hm := redDiv7_nonneg (sub_nonneg.mpr hle) (Stage2.ptPlace (diskPt7 Q))
        rw [Finsupp.zero_apply, map_sub, Finsupp.sub_apply, redDiv7_ptPlace, redPt7_diskParamPt,
          Finsupp.single_eq_same, redDiv7_RLineQ7_disk_eq_zero l Q] at hm; omega
      have hdisj_g : Disjoint (Stage2.divFuncRaw (uGoldRatioF ℚ_[7] k)).support (tinyDiv [(Q, m, 0)]).support := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        have hvQ : v = Stage2.ptPlace (diskParamPt Q m) ∨ v = Stage2.ptPlace (diskParamPt Q 0) := by
          by_contra hnot; push Not at hnot; rw [Finsupp.mem_support_iff] at hv2; apply hv2
          simp only [tinyDiv, add_zero, Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1,
            Finsupp.single_eq_of_ne hnot.2, sub_self]
        have hdiv_eq : Stage2.divFuncRaw (uGoldRatioF ℚ_[7] k) =
            (RLineF ℚ_[7] 0 - RLineF ℚ_[7] k.succ) - (basisDiv0Q7 k).1 := by
          have h := WBasisQ7_eq_add_divFunc k; change RLineF ℚ_[7] 0 - RLineF ℚ_[7] k.succ = _ at h
          rw [h]; abel
        rw [hdiv_eq, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.sub_apply] at hv1
        have hnot_b : ∀ n : ℤ_[7], (basisDiv0Q7 k).1 (Stage2.ptPlace (diskParamPt Q n)) = 0 := fun n => by
          have h1 : Stage2.ptPlace (diskParamPt Q n) ≠ Stage2.ptPlace (basisPtQ7 k) := fun heq => by
            rw [basisPtQ7_eq_diskParamPt] at heq; exact hk (ptPlace_diskParamPt_inj heq).1
          have h2 : Stage2.ptPlace (diskParamPt Q n) ≠ Stage2.Place.inf .P0 := fun heq => by
            rw [← ptPlace_diskParamPt_inf .P0] at heq; exact h0 (ptPlace_diskParamPt_inj heq).1
          simp only [basisDiv0Q7, Finsupp.sub_apply, Finsupp.single_eq_of_ne h1,
            Finsupp.single_eq_of_ne h2, sub_self]
        rcases hvQ with rfl | rfl
        · exact hv1 (by rw [Finsupp.notMem_support_iff.mp (hnot_sup 0 m),
            Finsupp.notMem_support_iff.mp (hnot_sup k.succ m), hnot_b m]; ring)
        · exact hv1 (by rw [Finsupp.notMem_support_iff.mp (hnot_sup 0 0),
            Finsupp.notMem_support_iff.mp (hnot_sup k.succ 0), hnot_b 0]; ring)
      have hdisj_b : Disjoint (tinyDiv [(Q, m, 0)]).support (basisDiv0Q7 k).1.support := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        have hvQ : v = Stage2.ptPlace (diskParamPt Q m) ∨ v = Stage2.ptPlace (diskParamPt Q 0) := by
          by_contra hnot; push Not at hnot; rw [Finsupp.mem_support_iff] at hv1; apply hv1
          simp only [tinyDiv, add_zero, Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1,
            Finsupp.single_eq_of_ne hnot.2, sub_self]
        have hnot_b : ∀ n : ℤ_[7], (basisDiv0Q7 k).1 (Stage2.ptPlace (diskParamPt Q n)) = 0 := fun n => by
          have h1 : Stage2.ptPlace (diskParamPt Q n) ≠ Stage2.ptPlace (basisPtQ7 k) := fun heq => by
            rw [basisPtQ7_eq_diskParamPt] at heq; exact hk (ptPlace_diskParamPt_inj heq).1
          have h2 : Stage2.ptPlace (diskParamPt Q n) ≠ Stage2.Place.inf .P0 := fun heq => by
            rw [← ptPlace_diskParamPt_inf .P0] at heq; exact h0 (ptPlace_diskParamPt_inj heq).1
          simp only [basisDiv0Q7, Finsupp.sub_apply, Finsupp.single_eq_of_ne h1,
            Finsupp.single_eq_of_ne h2, sub_self]
        rw [Finsupp.mem_support_iff] at hv2
        rcases hvQ with rfl | rfl <;> exact hv2 (hnot_b _)
      have hdiv_add : WBasisQ7 k = basisDiv0Q7 k + Stage2.divFunc (uGoldRatioF ℚ_[7] k) :=
        Subtype.ext (WBasisQ7_eq_add_divFunc k)
      rw [hdiv_add, h7LocQ7_add_right hdisj_b hdisj_g.symm, h7LocQ7_tiny_basisDiv k Q hQ m,
        h7LocQ7_symm, h7LocQ7_divFunc (uGoldRatioF ℚ_[7] k) ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ hdisj_g]
      have huA := goldLinePS_unit 0 Q h0
      have huB := goldLinePS_unit k.succ Q (by fin_cases k <;> exact hk)
      have hev_g : log7 (Stage2.evalDiv (uGoldRatioF ℚ_[7] k) (tinyDiv [(Q, m, 0)])) =
          intPS (derivPS (goldLinePS 0 Q) * psInv7 (goldLinePS 0 Q) huA -
            derivPS (goldLinePS k.succ Q) * psInv7 (goldLinePS k.succ Q) huB) m := by
        have hev_lin : ∀ (l : Fin 4) (n : ℤ_[7]),
            Stage2.evalV 1 (goldLine (R := ℚ_[7]) l) ((diskParam Q n).1 : ℚ_[7])
              ((diskParam Q n).2.1 : ℚ_[7]) ((diskParam Q n).2.2 : ℚ_[7]) =
            ((evalPS (7 * n) (dvd_mul_right 7 n) (goldLinePS l Q) : ℤ_[7]) : ℚ_[7]) := fun l n => by
          have h2 : ((2 : ℤ_[7]) : ℚ_[7]) = 2 := by norm_cast
          have h3 : ((3 : ℤ_[7]) : ℚ_[7]) = 3 := by norm_cast
          match l with
          | 0 | 1 =>
            rw [goldLine_eq, Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskParam_coe_qfPoly Q n)]
            simp only [goldLinePS, diskParam, DiskSpec.param, map_add, map_sub, map_mul, map_ofNat,
              PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, h3]; ring
          | 2 =>
            rw [goldLine_eq, Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskParam_coe_qfPoly Q n)]
            simp only [goldLinePS, diskParam, DiskSpec.param, map_add, map_sub,
              PadicInt.coe_add, PadicInt.coe_sub]; ring
          | 3 =>
            rw [goldLine_eq, Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskParam_coe_qfPoly Q n)]
            simp only [goldLinePS, diskParam, DiskSpec.param, map_add, map_sub, map_mul, map_ofNat,
              PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, h2]; ring
        have hnz_u : ∀ (u : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0 →
            ∀ n : ℤ_[7], ((evalPS (7 * n) (dvd_mul_right 7 n) u : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun u hu n h0 => by
          have hz := PadicInt.coe_eq_zero.mp h0
          have hm := toZMod_evalPS (dvd_mul_right 7 n) u
          rw [hz, map_zero] at hm; exact hu hm.symm
        have hA1 : Stage2.evalV 1 (goldLine (R := ℚ_[7]) 0) ((diskParam Q m).1 : ℚ_[7])
            ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7]) ≠ 0 := by rw [hev_lin]; exact hnz_u _ huA m
        have hB1 : Stage2.evalV 1 (goldLine (R := ℚ_[7]) k.succ) ((diskParam Q m).1 : ℚ_[7])
            ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7]) ≠ 0 := by rw [hev_lin]; exact hnz_u _ huB m
        have hA0 : Stage2.evalV 1 (goldLine (R := ℚ_[7]) 0) ((diskParam Q 0).1 : ℚ_[7])
            ((diskParam Q 0).2.1 : ℚ_[7]) ((diskParam Q 0).2.2 : ℚ_[7]) ≠ 0 := by rw [hev_lin]; exact hnz_u _ huA 0
        have hB0 : Stage2.evalV 1 (goldLine (R := ℚ_[7]) k.succ) ((diskParam Q 0).1 : ℚ_[7])
            ((diskParam Q 0).2.1 : ℚ_[7]) ((diskParam Q 0).2.2 : ℚ_[7]) ≠ 0 := by rw [hev_lin]; exact hnz_u _ huB 0
        have hdiv := Stage2.evalDiv_divHomRatio_ptPlace (d := 1) (F := ℚ_[7])
          (hne1 := diskParam_coe_ne Q m) (hQ1 := diskParam_coe_qfPoly Q m)
          (hne2 := diskParam_coe_ne Q 0) (hQ2 := diskParam_coe_qfPoly Q 0) hA1 hB1 hA0 hB0
        have hu_eq : Stage2.toFuncFieldUnit 1 (goldLine 0) (fun h => hA1 (by rw [h, Stage2.evalV_zero])) /
            Stage2.toFuncFieldUnit 1 (goldLine k.succ) (fun h => hB1 (by rw [h, Stage2.evalV_zero])) =
            uGoldRatioF ℚ_[7] k := by ext; rfl
        dsimp only at hdiv; rw [hu_eq] at hdiv
        have ht : tinyDiv [(Q, m, 0)] =
            Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 -
            Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) 1 := by simp [tinyDiv]
        rw [ht]; unfold diskParamPt; rw [hdiv, hev_lin 0 m, hev_lin k.succ m, hev_lin 0 0, hev_lin k.succ 0]
        have hre : ((evalPS (7 * m) (dvd_mul_right 7 m) (goldLinePS 0 Q) : ℤ_[7]) : ℚ_[7]) /
            ((evalPS (7 * m) (dvd_mul_right 7 m) (goldLinePS k.succ Q) : ℤ_[7]) : ℚ_[7]) /
            (((evalPS (7 * 0) (dvd_mul_right 7 0) (goldLinePS 0 Q) : ℤ_[7]) : ℚ_[7]) /
             ((evalPS (7 * 0) (dvd_mul_right 7 0) (goldLinePS k.succ Q) : ℤ_[7]) : ℚ_[7])) =
            (((evalPS (7 * m) (dvd_mul_right 7 m) (goldLinePS 0 Q) : ℤ_[7]) : ℚ_[7]) /
             ((evalPS (7 * 0) (dvd_mul_right 7 0) (goldLinePS 0 Q) : ℤ_[7]) : ℚ_[7])) /
            (((evalPS (7 * m) (dvd_mul_right 7 m) (goldLinePS k.succ Q) : ℤ_[7]) : ℚ_[7]) /
             ((evalPS (7 * 0) (dvd_mul_right 7 0) (goldLinePS k.succ Q) : ℤ_[7]) : ℚ_[7])) := by
          field_simp [hnz_u _ huA 0, hnz_u _ huB m, hnz_u _ huB 0]
        rw [hre, log7_div (div_ne_zero (hnz_u _ huA m) (hnz_u _ huA 0)) (div_ne_zero (hnz_u _ huB m) (hnz_u _ huB 0))]
        have hlogA := log7_evalPS_div_eq_intPS_logDeriv (goldLinePS 0 Q) huA m 0
        have hlogB := log7_evalPS_div_eq_intPS_logDeriv (goldLinePS k.succ Q) huB m 0
        dsimp only at hlogA hlogB; rw [intPS_zero, sub_zero] at hlogA hlogB
        rw [hlogA, hlogB]
        have hsub : ∀ a b : PowerSeries ℤ_[7], intPS (a - b) m = intPS a m - intPS b m := fun a b => by
          have h := intPS_add (a - b) b m; rw [sub_add_cancel] at h; linear_combination -h
        rw [hsub]; rfl
      rw [hev_g]; simp only [nuWBasisPS, h0, hk, ↓reduceDIte, intPS_add]; ring

/-! ### Computable `toModSerN 4 (nuWBasisPS k Q)` and `toZModPow5_h7LocQ7_tiny_WBasis` -/

/-- Derivative of a `ModSerN (N + 1)` down to `ModSerN N`. -/
def modSerN_deriv {N : ℕ} (a : ModSerN (N + 1)) : ModSerN N :=
  ⟨fun i => ((i.1 + 1 : ℕ) : ZMod (7 ^ 5)) * a.coeff ⟨i.1 + 1, by omega⟩⟩

/-- Truncate `ModSerN M` to `ModSerN N` for `N ≤ M`. -/
def modSerN_trunc {M N : ℕ} (h : N ≤ M) (a : ModSerN M) : ModSerN N :=
  ⟨fun i => a.coeff ⟨i.1, by omega⟩⟩

/-- Convert `ModSer5` into `ModSerN 5`. -/
def modSer5ToN5 (s : ModSer5) : ModSerN 5 :=
  ⟨![s.c0, s.c1, s.c2, s.c3, s.c4]⟩

lemma toModSerN5_eq_modSer5ToN5 (f : PowerSeries ℤ_[7]) :
    toModSerN 5 f = modSer5ToN5 (toModSer5 f) := by
  apply ModSerN.ext; funext i; fin_cases i <;> rfl

lemma toModSerN_derivPS {N : ℕ} (f : PowerSeries ℤ_[7]) :
    toModSerN N (derivPS f) = modSerN_deriv (toModSerN (N + 1) f) := by
  apply ModSerN.ext; funext i; dsimp only [toModSerN, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, modSerN_deriv, derivPS]
  rw [PowerSeries.coeff_mk, map_mul, map_natCast]

lemma toModSerN_psDivX {N : ℕ} (f : PowerSeries ℤ_[7]) :
    toModSerN N (psDivX f) = ModSerN.divXPow 1 (toModSerN (N + 1) f) := by
  apply ModSerN.ext; funext i; dsimp only [toModSerN, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ModSerN.divXPow, psDivX]
  rw [PowerSeries.coeff_mk]

lemma toModSerN_trunc {M N : ℕ} (h : N ≤ M) (f : PowerSeries ℤ_[7]) :
    toModSerN N f = modSerN_trunc h (toModSerN M f) := by
  apply ModSerN.ext; funext i; rfl

lemma toModSerN_psInv7 {N : ℕ} (hN : 0 < N) (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0) :
    toModSerN N (psInv7 u hu) = ModSerN.invUnit hN (toModSerN N u) := by
  have hm := congrArg (toModSerN N) (psInv7_mul u hu)
  rw [map_mul, map_one] at hm
  have hu0 : mod5To7 ((toModSerN N u).coeff ⟨0, hN⟩) ≠ 0 := by
    change ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (PadicInt.toZModPow 5 (PowerSeries.coeff 0 u)) ≠ 0
    rwa [toZMod_comp_toZModPow 5 (by omega), PowerSeries.coeff_zero_eq_constantCoeff]
  have hinv := ModSerN.mul_invUnit hN (toModSerN N u) hu0
  exact ModSerN.eq_of_mul_eq_one (by rw [mul_comm]; exact hm) (by rw [mul_comm]; exact hinv)

/-- Computable `ModSerN 8` coordinates `(x, y, z, invDQ)` on `P0, P1, P2, P4`. -/
def coordsN8_P0124 : Fin 4 → ModSerN 8 × ModSerN 8 × ModSerN 8 × ModSerN 8
  | 0 =>
    let x := ModSerN.one 8; let y := ModSerN.lin 8 0; let z := w8_P0
    (x, y, z, ModSerN.invUnit (by omega) (qfDz x y z))
  | 1 =>
    let x := w8_P1; let y := ModSerN.one 8; let z := ModSerN.lin 8 0
    (x, y, z, ModSerN.invUnit (by omega) (qfDx x y z))
  | 2 =>
    let x := ModSerN.one 8; let y := ModSerN.lin 8 1; let z := w8_P2
    (x, y, z, ModSerN.invUnit (by omega) (qfDz x y z))
  | 3 =>
    let x := ModSerN.one 8; let y := ModSerN.lin 8 1; let z := w8_P4
    (x, y, z, ModSerN.invUnit (by omega) (qfDz x y z))

private lemma toModSerN8_coords_P0124 (l : Fin 4) :
    toModSerN 8 (diskSpec (goldBaseDisk l)).xPS = (coordsN8_P0124 l).1 ∧
    toModSerN 8 (diskSpec (goldBaseDisk l)).yPS = (coordsN8_P0124 l).2.1 ∧
    toModSerN 8 (diskSpec (goldBaseDisk l)).zPS = (coordsN8_P0124 l).2.2.1 ∧
    toModSerN 8 (diskSpec (goldBaseDisk l)).invDQPS = (coordsN8_P0124 l).2.2.2 := by
  have hinv_eq : ∀ (Q : Disk11) (dN : ModSerN 8),
      toModSerN 8 ((diskSpec Q).dQImpPS (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) = dN →
      mod5To7 (dN.coeff ⟨0, by omega⟩) ≠ 0 →
      toModSerN 8 (diskSpec Q).invDQPS = ModSerN.invUnit (by omega) dN := fun Q dN hdN hu => by
    have hm := congrArg (toModSerN 8) (diskSpec Q).invDQPS_mul
    rw [map_mul, map_one, hdN] at hm
    exact ModSerN.eq_of_mul_eq_one hm (by rw [mul_comm]; exact ModSerN.mul_invUnit (by omega) dN hu)
  match l with
  | 0 =>
    have hx : toModSerN 8 (diskSpec .P0).xPS = ModSerN.one 8 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]; rfl
    have hy : toModSerN 8 (diskSpec .P0).yPS = ModSerN.lin 8 0 := by simpa [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW] using toModSerN_C_add_X 8 (0 : ℤ_[7])
    have hz : toModSerN 8 (diskSpec .P0).zPS = w8_P0 := toModSerN8_implicitPS_P0
    refine ⟨hx, hy, hz, hinv_eq .P0 _ ?_ (by decide +kernel)⟩
    change toModSerN 8 (qfDz (diskSpec .P0).xPS (diskSpec .P0).yPS (diskSpec .P0).zPS) = _
    rw [Stage2.map_qfDz, hx, hy, hz]
  | 1 =>
    have hx : toModSerN 8 (diskSpec .P1).xPS = w8_P1 := toModSerN8_implicitPS_P1
    have hy : toModSerN 8 (diskSpec .P1).yPS = ModSerN.one 8 := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]; rfl
    have hz : toModSerN 8 (diskSpec .P1).zPS = ModSerN.lin 8 0 := by simpa [diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW] using toModSerN_C_add_X 8 (0 : ℤ_[7])
    refine ⟨hx, hy, hz, hinv_eq .P1 _ ?_ (by decide +kernel)⟩
    change toModSerN 8 (qfDx (diskSpec .P1).xPS (diskSpec .P1).yPS (diskSpec .P1).zPS) = _
    rw [Stage2.map_qfDx, hx, hy, hz]
  | 2 =>
    have hx : toModSerN 8 (diskSpec .P2).xPS = ModSerN.one 8 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]; rfl
    have hy : toModSerN 8 (diskSpec .P2).yPS = ModSerN.lin 8 1 := by simpa [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW] using toModSerN_C_add_X 8 (1 : ℤ_[7])
    have hz : toModSerN 8 (diskSpec .P2).zPS = w8_P2 := toModSerN8_implicitPS_P2
    refine ⟨hx, hy, hz, hinv_eq .P2 _ ?_ (by decide +kernel)⟩
    change toModSerN 8 (qfDz (diskSpec .P2).xPS (diskSpec .P2).yPS (diskSpec .P2).zPS) = _
    rw [Stage2.map_qfDz, hx, hy, hz]
  | 3 =>
    have hx : toModSerN 8 (diskSpec .P4).xPS = ModSerN.one 8 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]; rfl
    have hy : toModSerN 8 (diskSpec .P4).yPS = ModSerN.lin 8 1 := by simpa [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW] using toModSerN_C_add_X 8 (1 : ℤ_[7])
    have hz : toModSerN 8 (diskSpec .P4).zPS = w8_P4 := toModSerN8_implicitPS_P4
    refine ⟨hx, hy, hz, hinv_eq .P4 _ ?_ (by decide +kernel)⟩
    change toModSerN 8 (qfDz (diskSpec .P4).xPS (diskSpec .P4).yPS (diskSpec .P4).zPS) = _
    rw [Stage2.map_qfDz, hx, hy, hz]

/-- Computable `ModSerN 4` truncation of `nuWBasisPS k Q` for ALL 33 pairs `(k, Q)`. -/
def nuWBasis4 (k : Fin 3) (Q : Disk11) : ModSerN 4 :=
  let dlog4 (s5 : ModSerN 5) : ModSerN 4 :=
    modSerN_deriv s5 * ModSerN.invUnit (by omega) (modSerN_trunc (by omega) s5)
  let gold5 (l : Fin 4) (x y z : ModSerN 5) : ModSerN 5 :=
    match l with
    | 0 => y + 3 * z
    | 1 => x - 3 * z
    | 2 => x - y + z
    | 3 => x + y - 2 * z
  if Q = .P0 then
    let c := coordsN8_P0124 0
    let x8 := c.1; let y8 := c.2.1; let z8 := c.2.2.1; let inv8 := c.2.2.2
    let z2_6 : ModSerN 6 := ModSerN.divXPow 1 (ModSerN.divXPow 1 z8)
    let aU5 : ModSerN 5 := modSerN_trunc (by omega) (ModSerN.divXPow 1 (y8 + 3 * z8))
    let bU5 : ModSerN 5 := gold5 k.succ (modSerN_trunc (by omega) x8) (modSerN_trunc (by omega) y8) (modSerN_trunc (by omega) z8)
    let dlogPart := dlog4 aU5 - dlog4 bU5
    let nuPart : ModSerN 4 := match k with
      | 0 =>
        let num5 : ModSerN 5 := modSerN_trunc (by omega) y8 * modSerN_trunc (by omega) inv8 +
          modSerN_trunc (by omega) z2_6 - modSerN_trunc (by omega) inv8
        ModSerN.divXPow 1 num5 * ModSerN.invUnit (by omega) (modSerN_trunc (by omega) z2_6)
      | 1 =>
        let num5 : ModSerN 5 := modSerN_trunc (by omega) z2_6 - modSerN_trunc (by omega) inv8
        ModSerN.divXPow 1 num5 * ModSerN.invUnit (by omega) (modSerN_trunc (by omega) z2_6)
      | 2 =>
        let dt5 : ModSerN 5 := modSerN_trunc (by omega) (ModSerN.divXPow 1 (y8 - z8))
        let z5 : ModSerN 5 := modSerN_trunc (by omega) z8
        let num5 : ModSerN 5 := dt5 - (1 - 3 * z5 + z5 ^ 2) * modSerN_trunc (by omega) inv8
        ModSerN.divXPow 1 num5 * ModSerN.invUnit (by omega) (modSerN_trunc (by omega) dt5)
    nuPart + dlogPart
  else if Q = basisDisk k then
    let x5 := modSer5ToN5 (diskX5 Q); let y5 := modSer5ToN5 (diskY5 Q); let z5 := modSer5ToN5 (diskZ5 Q)
    let dlogA := dlog4 (gold5 0 x5 y5 z5)
    match k with
    | 0 =>
      let c := coordsN8_P0124 1
      let x8 := c.1; let z8 := c.2.2.1; let inv8 := c.2.2.2
      let bU5 : ModSerN 5 := modSerN_trunc (by omega) (ModSerN.divXPow 1 (x8 - 3 * z8))
      let num5 : ModSerN 5 := (1 - modSerN_trunc (by omega) x8) * modSerN_trunc (by omega) inv8 - 1
      ModSerN.divXPow 1 num5 + (dlogA - dlog4 bU5)
    | 1 =>
      let c := coordsN8_P0124 2
      let x8 := c.1; let y8 := c.2.1; let z8 := c.2.2.1; let inv8 := c.2.2.2
      let bU5 : ModSerN 5 := modSerN_trunc (by omega) (ModSerN.divXPow 1 (x8 - y8 + z8))
      let z1_5 : ModSerN 5 := modSerN_trunc (by omega) (ModSerN.divXPow 1 z8)
      let num5 : ModSerN 5 := -(modSerN_trunc (by omega) y8 * modSerN_trunc (by omega) inv8) - z1_5
      ModSerN.divXPow 1 num5 * ModSerN.invUnit (by omega) (modSerN_trunc (by omega) z1_5) + (dlogA - dlog4 bU5)
    | 2 =>
      let c := coordsN8_P0124 3
      let x8 := c.1; let y8 := c.2.1; let z8 := c.2.2.1; let inv8 := c.2.2.2
      let bU5 : ModSerN 5 := modSerN_trunc (by omega) (ModSerN.divXPow 1 (x8 + y8 - 2 * z8))
      let dt5 : ModSerN 5 := modSerN_trunc (by omega) (ModSerN.divXPow 1 (y8 - z8))
      let z5 : ModSerN 5 := modSerN_trunc (by omega) z8
      let num5 : ModSerN 5 := -((1 - 3 * z5 + z5 ^ 2) * modSerN_trunc (by omega) inv8) - dt5
      ModSerN.divXPow 1 num5 * ModSerN.invUnit (by omega) (modSerN_trunc (by omega) dt5) + (dlogA - dlog4 bU5)
  else
    let x5 := modSer5ToN5 (diskX5 Q); let y5 := modSer5ToN5 (diskY5 Q); let z5 := modSer5ToN5 (diskZ5 Q)
    let x4 := modSerN_trunc (by omega) x5; let y4 := modSerN_trunc (by omega) y5; let z4 := modSerN_trunc (by omega) z5
    let u4 := ModSerN.ofConst 4 (diskSign5 Q) * modSerN_trunc (by omega) (modSer5ToN5 (diskInvDQ5 Q))
    let nu4 : ModSerN 4 := match k with
      | 0 =>
        if Q = .P2 then y4 * ModSerN.invUnit (by omega) (ModSerN.divXPow 1 z5) * u4
        else y4 * (y4 - x4) * ModSerN.invUnit (by omega) z4 * u4
      | 1 =>
        if Q = .P1 then -(ModSerN.divXPow 1 x5) * u4
        else -(x4 * y4 * ModSerN.invUnit (by omega) z4 * u4)
      | 2 => -((x4 ^ 2 - 3 * x4 * z4 + z4 ^ 2) * ModSerN.invUnit (by omega) (y4 - z4) * u4)
    nu4 + (dlog4 (gold5 0 x5 y5 z5) - dlog4 (gold5 k.succ x5 y5 z5))

theorem toModSerN4_nuWBasisPS (k : Fin 3) (Q : Disk11) :
    toModSerN 4 (nuWBasisPS k Q) = nuWBasis4 k Q := by
  have hdlog : ∀ (f : PowerSeries ℤ_[7]) (hf : PadicInt.toZMod (PowerSeries.constantCoeff f) ≠ 0),
      toModSerN 4 (derivPS f * psInv7 f hf) =
        modSerN_deriv (toModSerN 5 f) * ModSerN.invUnit (by omega) (modSerN_trunc (by omega) (toModSerN 5 f)) := fun f hf => by
    rw [map_mul, toModSerN_derivPS, toModSerN_psInv7 (by omega), toModSerN_trunc (by omega : 4 ≤ 5)]
  have h5_coords : ∀ D : Disk11,
      toModSerN 5 (diskSpec D).xPS = modSer5ToN5 (diskX5 D) ∧
      toModSerN 5 (diskSpec D).yPS = modSer5ToN5 (diskY5 D) ∧
      toModSerN 5 (diskSpec D).zPS = modSer5ToN5 (diskZ5 D) ∧
      toModSerN 5 (diskSpec D).invDQPS = modSer5ToN5 (diskInvDQ5 D) := fun D => by
    rcases toModSer5_coords D with ⟨hx, hy, hz⟩
    exact ⟨by rw [toModSerN5_eq_modSer5ToN5, hx], by rw [toModSerN5_eq_modSer5ToN5, hy],
      by rw [toModSerN5_eq_modSer5ToN5, hz], by rw [toModSerN5_eq_modSer5ToN5, toModSer5_invDQPS]⟩
  have hgold : ∀ (N : ℕ) (l : Fin 4) (D : Disk11),
      toModSerN N (goldLinePS l D) =
        match l with
        | 0 => toModSerN N (diskSpec D).yPS + 3 * toModSerN N (diskSpec D).zPS
        | 1 => toModSerN N (diskSpec D).xPS - 3 * toModSerN N (diskSpec D).zPS
        | 2 => toModSerN N (diskSpec D).xPS - toModSerN N (diskSpec D).yPS + toModSerN N (diskSpec D).zPS
        | 3 => toModSerN N (diskSpec D).xPS + toModSerN N (diskSpec D).yPS - 2 * toModSerN N (diskSpec D).zPS := fun N l D => by
    fin_cases l <;> simp [goldLinePS, map_add, map_sub, map_mul, map_ofNat]
  have hsign : ∀ D : Disk11, toModSerN 4 (PowerSeries.C (diskSpec D).sign) = ModSerN.ofConst 4 (diskSign5 D) := fun D => by
    apply ModSerN.ext; funext i; fin_cases i <;> cases D <;> simp [toModSerN, diskSpec, DiskSpec.sign, diskSign5]
  by_cases h0 : Q = .P0
  · subst h0
    rcases toModSerN8_coords_P0124 0 with ⟨hx8, hy8, hz8, hi8⟩
    dsimp only [goldBaseDisk] at hx8 hy8 hz8 hi8
    simp only [nuWBasisPS, nuWBasis4, ↓reduceDIte, ↓reduceIte, map_add, map_sub, hdlog]
    have htrunc : ∀ (M N : ℕ) (h : N ≤ M) (f : PowerSeries ℤ_[7]), toModSerN N f = modSerN_trunc h (toModSerN M f) :=
      fun _ _ h f => toModSerN_trunc h f
    have haU : toModSerN 5 (psDivX (goldLinePS 0 .P0)) =
        modSerN_trunc (by omega : 5 ≤ 7) (ModSerN.divXPow 1 ((coordsN8_P0124 0).2.1 + 3 * (coordsN8_P0124 0).2.2.1)) := by
      rw [htrunc 7 5 (by omega), toModSerN_psDivX, hgold 8 0 .P0, hy8, hz8]
    have hbU : toModSerN 5 (goldLinePS k.succ .P0) =
        match k.succ with
        | 0 => modSerN_trunc (by omega : 5 ≤ 8) (coordsN8_P0124 0).2.1 + 3 * modSerN_trunc (by omega : 5 ≤ 8) (coordsN8_P0124 0).2.2.1
        | 1 => modSerN_trunc (by omega : 5 ≤ 8) (coordsN8_P0124 0).1 - 3 * modSerN_trunc (by omega : 5 ≤ 8) (coordsN8_P0124 0).2.2.1
        | 2 => modSerN_trunc (by omega : 5 ≤ 8) (coordsN8_P0124 0).1 - modSerN_trunc (by omega : 5 ≤ 8) (coordsN8_P0124 0).2.1 + modSerN_trunc (by omega : 5 ≤ 8) (coordsN8_P0124 0).2.2.1
        | 3 => modSerN_trunc (by omega : 5 ≤ 8) (coordsN8_P0124 0).1 + modSerN_trunc (by omega : 5 ≤ 8) (coordsN8_P0124 0).2.1 - 2 * modSerN_trunc (by omega : 5 ≤ 8) (coordsN8_P0124 0).2.2.1 := by
      rw [hgold 5 k.succ .P0, htrunc 8 5 (by omega) (diskSpec .P0).xPS,
        htrunc 8 5 (by omega) (diskSpec .P0).yPS, htrunc 8 5 (by omega) (diskSpec .P0).zPS, hx8, hy8, hz8]
      fin_cases k <;> rfl
    have hz2_6 : toModSerN 6 (psDivX (psDivX (diskSpec .P0).zPS)) = ModSerN.divXPow 1 (ModSerN.divXPow 1 (coordsN8_P0124 0).2.2.1) := by
      rw [toModSerN_psDivX, toModSerN_psDivX, hz8]
    have hz2_5 : toModSerN 5 (psDivX (psDivX (diskSpec .P0).zPS)) =
        modSerN_trunc (by omega : 5 ≤ 6) (ModSerN.divXPow 1 (ModSerN.divXPow 1 (coordsN8_P0124 0).2.2.1)) := by
      rw [htrunc 6 5 (by omega), hz2_6]
    have hz2_4 : toModSerN 4 (psDivX (psDivX (diskSpec .P0).zPS)) =
        modSerN_trunc (by omega : 4 ≤ 6) (ModSerN.divXPow 1 (ModSerN.divXPow 1 (coordsN8_P0124 0).2.2.1)) := by
      rw [htrunc 6 4 (by omega), hz2_6]
    rw [haU, hbU]
    match k with
    | 0 =>
      rw [map_mul, toModSerN_psDivX, toModSerN_psInv7 (by omega : 0 < 4), map_sub, map_add, map_mul,
        htrunc 8 5 (by omega) (diskSpec .P0).yPS, htrunc 8 5 (by omega) (diskSpec .P0).invDQPS,
        hy8, hi8, hz2_5, hz2_4]; rfl
    | 1 =>
      rw [map_mul, toModSerN_psDivX, toModSerN_psInv7 (by omega : 0 < 4), map_sub,
        htrunc 8 5 (by omega) (diskSpec .P0).invDQPS, hi8, hz2_5, hz2_4]; rfl
    | 2 =>
      have hdt5 : toModSerN 5 (psDivX ((diskSpec .P0).yPS - (diskSpec .P0).zPS)) =
          modSerN_trunc (by omega : 5 ≤ 7) (ModSerN.divXPow 1 ((coordsN8_P0124 0).2.1 - (coordsN8_P0124 0).2.2.1)) := by
        rw [htrunc 7 5 (by omega), toModSerN_psDivX, map_sub, hy8, hz8]
      have hdt4 : toModSerN 4 (psDivX ((diskSpec .P0).yPS - (diskSpec .P0).zPS)) =
          modSerN_trunc (by omega : 4 ≤ 5) (modSerN_trunc (by omega : 5 ≤ 7) (ModSerN.divXPow 1 ((coordsN8_P0124 0).2.1 - (coordsN8_P0124 0).2.2.1))) := by
        rw [htrunc 5 4 (by omega), hdt5]
      rw [map_mul, toModSerN_psDivX, toModSerN_psInv7 (by omega : 0 < 4), map_sub, map_mul,
        map_add, map_sub, map_pow, map_mul, map_one, map_ofNat,
        htrunc 8 5 (by omega) (diskSpec .P0).zPS, htrunc 8 5 (by omega) (diskSpec .P0).invDQPS,
        hz8, hi8, hdt5, hdt4]; rfl
  · by_cases hk : Q = basisDisk k
    · subst hk
      have htrunc : ∀ (M N : ℕ) (h : N ≤ M) (f : PowerSeries ℤ_[7]), toModSerN N f = modSerN_trunc h (toModSerN M f) :=
        fun _ _ h f => toModSerN_trunc h f
      match k with
      | 0 =>
        change toModSerN 4 (nuWBasisPS 0 .P1) = nuWBasis4 0 .P1
        rcases h5_coords .P1 with ⟨_, hy5, hz5, _⟩
        rcases toModSerN8_coords_P0124 1 with ⟨hx8, _, hz8, hi8⟩
        dsimp only [goldBaseDisk] at hx8 hz8 hi8
        have hbU : toModSerN 5 (psDivX (goldLinePS 1 .P1)) =
            modSerN_trunc (by omega : 5 ≤ 7) (ModSerN.divXPow 1 ((coordsN8_P0124 1).1 - 3 * (coordsN8_P0124 1).2.2.1)) := by
          rw [htrunc 7 5 (by omega), toModSerN_psDivX, hgold 8 1 .P1, hx8, hz8]
        have hs1 : (diskSpec .P1).sign = 1 := by simp [diskSpec, DiskSpec.sign]
        have hne0 : ¬ (Disk11.P1 = .P0) := by decide
        have hbk : basisDisk 0 = .P1 := rfl
        simp only [nuWBasisPS, nuWBasis4, hne0, hbk, ↓reduceDIte, ↓reduceIte]
        rw [map_add, map_sub, hdlog, hdlog, hgold 5 0 .P1, hy5, hz5, hbU, hs1, map_one, one_mul,
          toModSerN_psDivX, map_sub, map_mul, map_sub, map_one,
          htrunc 8 5 (by omega) (diskSpec .P1).xPS, htrunc 8 5 (by omega) (diskSpec .P1).invDQPS, hx8, hi8]
      | 1 =>
        change toModSerN 4 (nuWBasisPS 1 .P2) = nuWBasis4 1 .P2
        rcases h5_coords .P2 with ⟨_, hy5, hz5, _⟩
        rcases toModSerN8_coords_P0124 2 with ⟨hx8, hy8, hz8, hi8⟩
        dsimp only [goldBaseDisk] at hx8 hy8 hz8 hi8
        have hbU : toModSerN 5 (psDivX (goldLinePS 2 .P2)) =
            modSerN_trunc (by omega : 5 ≤ 7) (ModSerN.divXPow 1 ((coordsN8_P0124 2).1 - (coordsN8_P0124 2).2.1 + (coordsN8_P0124 2).2.2.1)) := by
          rw [htrunc 7 5 (by omega), toModSerN_psDivX, hgold 8 2 .P2, hx8, hy8, hz8]
        have hz1_5 : toModSerN 5 (psDivX (diskSpec .P2).zPS) =
            modSerN_trunc (by omega : 5 ≤ 7) (ModSerN.divXPow 1 (coordsN8_P0124 2).2.2.1) := by
          rw [htrunc 7 5 (by omega), toModSerN_psDivX, hz8]
        have hz1_4 : toModSerN 4 (psDivX (diskSpec .P2).zPS) =
            modSerN_trunc (by omega : 4 ≤ 5) (modSerN_trunc (by omega : 5 ≤ 7) (ModSerN.divXPow 1 (coordsN8_P0124 2).2.2.1)) := by
          rw [htrunc 5 4 (by omega), hz1_5]
        have hs1 : (diskSpec .P2).sign = 1 := by simp [diskSpec, DiskSpec.sign]
        have hne0 : ¬ (Disk11.P2 = .P0) := by decide
        have hbk : basisDisk 1 = .P2 := rfl
        simp only [nuWBasisPS, nuWBasis4, hne0, hbk, ↓reduceDIte, ↓reduceIte]
        rw [map_add, map_sub, hdlog, hdlog, hgold 5 0 .P2, hy5, hz5, hbU, hs1, map_one, one_mul,
          map_mul, toModSerN_psDivX, toModSerN_psInv7 (by omega : 0 < 4),
          map_sub, map_neg, map_mul, htrunc 8 5 (by omega) (diskSpec .P2).yPS,
          htrunc 8 5 (by omega) (diskSpec .P2).invDQPS, hy8, hi8, hz1_5, hz1_4]
      | 2 =>
        change toModSerN 4 (nuWBasisPS 2 .P4) = nuWBasis4 2 .P4
        rcases h5_coords .P4 with ⟨_, hy5, hz5, _⟩
        rcases toModSerN8_coords_P0124 3 with ⟨hx8, hy8, hz8, hi8⟩
        dsimp only [goldBaseDisk] at hx8 hy8 hz8 hi8
        have hbU : toModSerN 5 (psDivX (goldLinePS 3 .P4)) =
            modSerN_trunc (by omega : 5 ≤ 7) (ModSerN.divXPow 1 ((coordsN8_P0124 3).1 + (coordsN8_P0124 3).2.1 - 2 * (coordsN8_P0124 3).2.2.1)) := by
          rw [htrunc 7 5 (by omega), toModSerN_psDivX, hgold 8 3 .P4, hx8, hy8, hz8]
        have hdt5 : toModSerN 5 (psDivX ((diskSpec .P4).yPS - (diskSpec .P4).zPS)) =
            modSerN_trunc (by omega : 5 ≤ 7) (ModSerN.divXPow 1 ((coordsN8_P0124 3).2.1 - (coordsN8_P0124 3).2.2.1)) := by
          rw [htrunc 7 5 (by omega), toModSerN_psDivX, map_sub, hy8, hz8]
        have hdt4 : toModSerN 4 (psDivX ((diskSpec .P4).yPS - (diskSpec .P4).zPS)) =
            modSerN_trunc (by omega : 4 ≤ 5) (modSerN_trunc (by omega : 5 ≤ 7) (ModSerN.divXPow 1 ((coordsN8_P0124 3).2.1 - (coordsN8_P0124 3).2.2.1))) := by
          rw [htrunc 5 4 (by omega), hdt5]
        have hs1 : (diskSpec .P4).sign = 1 := by simp [diskSpec, DiskSpec.sign]
        have hne0 : ¬ (Disk11.P4 = .P0) := by decide
        have hbk : basisDisk 2 = .P4 := rfl
        simp only [nuWBasisPS, nuWBasis4, hne0, hbk, ↓reduceDIte, ↓reduceIte]
        rw [map_add, map_sub, hdlog, hdlog, hgold 5 0 .P4, hy5, hz5, hbU, hs1, map_one, one_mul,
          map_mul, toModSerN_psDivX, toModSerN_psInv7 (by omega : 0 < 4),
          map_sub, map_neg, map_mul, map_add, map_sub, map_pow, map_mul, map_one, map_ofNat,
          htrunc 8 5 (by omega) (diskSpec .P4).zPS, htrunc 8 5 (by omega) (diskSpec .P4).invDQPS,
          hz8, hi8, hdt5, hdt4]
    · rcases h5_coords Q with ⟨hx5, hy5, hz5, hi5⟩
      have hx4 : toModSerN 4 (diskSpec Q).xPS = modSerN_trunc (by omega) (modSer5ToN5 (diskX5 Q)) := by
        rw [toModSerN_trunc (by omega : 4 ≤ 5), hx5]
      have hy4 : toModSerN 4 (diskSpec Q).yPS = modSerN_trunc (by omega) (modSer5ToN5 (diskY5 Q)) := by
        rw [toModSerN_trunc (by omega : 4 ≤ 5), hy5]
      have hz4 : toModSerN 4 (diskSpec Q).zPS = modSerN_trunc (by omega) (modSer5ToN5 (diskZ5 Q)) := by
        rw [toModSerN_trunc (by omega : 4 ≤ 5), hz5]
      have hi4 : toModSerN 4 (diskSpec Q).invDQPS = modSerN_trunc (by omega) (modSer5ToN5 (diskInvDQ5 Q)) := by
        rw [toModSerN_trunc (by omega : 4 ≤ 5), hi5]
      simp only [nuWBasisPS, nuWBasis4, h0, hk, ↓reduceDIte, ↓reduceIte, map_add, map_sub, hdlog,
        hgold 5 0 Q, hgold 5 k.succ Q, hx5, hy5, hz5]
      congr 1
      match k with
      | 0 =>
        dsimp only [nuPullPS]
        split_ifs with hP2
        · subst hP2
          rw [map_mul, map_mul, map_mul, toModSerN_psInv7 (by omega : 0 < 4), toModSerN_psDivX,
            hy4, hz5, hsign .P2, hi4]
        · rw [map_mul, map_mul, map_mul, map_mul, map_sub, toModSerN_psInv7 (by omega : 0 < 4),
            hx4, hy4, hz4, hsign Q, hi4]
      | 1 =>
        dsimp only [nuPullPS]
        split_ifs with hP1
        · subst hP1
          rw [map_mul, map_neg, map_mul, toModSerN_psDivX, hx5, hsign .P1, hi4]
        · rw [map_neg, map_mul, map_mul, map_mul, map_mul, toModSerN_psInv7 (by omega : 0 < 4),
            hx4, hy4, hz4, hsign Q, hi4]
      | 2 =>
        dsimp only [nuPullPS]
        simp only [map_neg, map_mul, map_add, map_sub, map_pow, map_ofNat,
          toModSerN_psInv7 (by omega : 0 < 4), hx4, hy4, hz4, hsign Q, hi4]

/-- Computable mod-`7^5` value of `h7LocQ7 (tinyDiv [(Q, m, 0)]) (WBasisQ7 k)`. -/
def h7TinyW5 (k : Fin 3) (Q : Disk11) (m : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  intModSerN4 (nuWBasis4 k Q) m +
    ∑ i : Fin 3, ((alphaBasis4 k i).val : ZMod (7 ^ 5)) * intModSer5 (diskOmega5 Q i) m

private lemma seven_mul_toZModPow5_eq_val4' (x : ℤ_[7]) :
    (7 : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 x =
      (7 : ZMod (7 ^ 5)) * ((PadicInt.toZModPow 4 x).val : ZMod (7 ^ 5)) := by
  have hc : ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4))
      (PadicInt.toZModPow 5 x - ((PadicInt.toZModPow 4 x).val : ZMod (7 ^ 5))) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val]
    have h1 := congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 7) 4 5 (by omega))) x
    rw [RingHom.comp_apply] at h1
    rw [h1, sub_self]
  set d := PadicInt.toZModPow 5 x - ((PadicInt.toZModPow 4 x).val : ZMod (7 ^ 5))
  have hd : (7 ^ 4 : ℕ) ∣ d.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4))),
      ZMod.natCast_zmod_val]; exact hc
  rcases hd with ⟨q, hq⟩
  have h0 : (7 : ZMod (7 ^ 5)) * d = 0 := by
    rw [← ZMod.natCast_zmod_val d, hq, Nat.cast_mul, ← mul_assoc,
      show (7 : ZMod (7 ^ 5)) * ((7 ^ 4 : ℕ) : ZMod (7 ^ 5)) = 0 by decide +kernel, zero_mul]
  dsimp only [d] at h0; linear_combination h0

theorem toZModPow5_h7LocQ7_tiny_WBasis (k : Fin 3) (Q : Disk11) (m : ℤ_[7]) :
    PadicInt.toZModPow 5 (h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ (WBasisQ7 k)) =
      h7TinyW5 k Q (PadicInt.toZModPow 5 m) := by
  rw [h7LocQ7_tiny_WBasis_all k Q m, map_add, map_sum, toZModPow5_intPS_eq_intModSerN4,
    toModSerN4_nuWBasisPS]
  unfold h7TinyW5; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  change PadicInt.toZModPow 5 (alphaBasis k i) * PadicInt.toZModPow 5 (intPS ((diskSpec Q).omegaPullPS i) m) = _
  rw [toZModPow5_intPS_eq_intModSer5, toModSer5_omegaPullPS]
  have h7fac : ∀ (s : ModSer5) (z : ZMod (7 ^ 5)),
      intModSer5 s z = 7 * (s.c0 * z + 1204 * s.c1 * z ^ 2 + 1617 * s.c2 * z ^ 3 + 686 * s.c3 * z ^ 4) := fun s z => by
    unfold intModSer5; ring
  rw [h7fac, ← mul_assoc, mul_comm (PadicInt.toZModPow 5 (alphaBasis k i)) 7,
    seven_mul_toZModPow5_eq_val4', toZModPow4_alphaBasis]
  ring

end BdmtvSplitCartan13.Stage4

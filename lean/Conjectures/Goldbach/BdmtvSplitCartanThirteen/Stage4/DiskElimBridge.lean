import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimBridgeCore

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination Bridge (`DiskElimBridge`)

Completes the zero-coupling bridge (ZERO imports from `AwayInter*`) from `DiskElimBridgeCore`
to the 11 residue-disk elimination certificates:
0. Universal computable `bidiffMod4` (`ModBiv4.invUnit`, `toModBiv4_bidiffBivPS_all`,
   `intModSerN4_eq_of_toZModPow4`, `pairThirdKindAll_toZModPow5_m4`) for ALL 110 pairs `(Q₁, Q₂)`.
1. `D0_altQ7`, `baseAltQ7`, `baseOffsetQ7`, exact rational `wAltQ7` decompositions (`P0..P6`),
   `h7LocQ7_tiny_baseAlt_rat`, `qcSeries_tiny_baseAlt_rat`, `toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat`.
2. `baseOffsetQ7` readout (`uRef_Z`, `uRef_XZ`, `uRef_XYZ`), the 6 vacant degree-1 lines
   `L1..L6` with exact Hensel roots mod `7^4`, and the 11 collision-free combos giving unified
   `h7TinyBaseAlt5` / `qcSeries_tiny_baseAlt` / `h7BaseDiv0BaseAlt5` for ALL 110 `(Q, B ≠ Q)` pairs.
3. `homSpace` verifiers (`pt_smul_le_divHom_of_coeff_zero`, `RLineQ7_le_divHom_of_mul_eq`),
   tangent-residual moving cubics (`tanCubic_moving_v3`), exact 5-term rational series
   (`TruncSerQ5`), and the `IsChowWDiv` / `chow_le_divHom_v3` / `chow_direct_split_3` bridge.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Classical Matrix Polynomial

/-! ## Section 0: Universal Computable `bidiffMod4` & `m mod 7^4` Reduction Lemmas -/

lemma zmod5_mul_inv_of_mod7 {a : ZMod (7 ^ 5)} (ha : mod5To7 a ≠ 0) : a * a⁻¹ = 1 := by
  have hnot7 : ¬ (7 ∣ a.val) := fun hd => ha (by
    rw [← ZMod.natCast_zmod_val a]; change ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (a.val : ZMod (7 ^ 5)) = 0
    rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hd)
  have hcop : Nat.Coprime a.val (7 ^ 5) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hnot7).symm.pow_right 5
  exact ZMod.mul_inv_of_unit a (by
    have := (ZMod.isUnit_iff_coprime a.val (7 ^ 5)).mpr hcop
    rwa [ZMod.natCast_zmod_val] at this)

/-! ## Section 1: `D0_altQ7`, `baseAltQ7`, `baseOffsetQ7`, and Rational `wAltQ7` (`P0..P6`) -/

/-- Reference line `L1 = X + Y + Z` in `V 1 R`. -/
def L1_V1_b (R : Type*) [CommRing R] : Stage2.V 1 R := Stage2.linFormV1 1 1 1

lemma L1_V1_Q7_ne : L1_V1_b ℚ_[7] ≠ 0 := fun h0 => by
  have h := Stage2.evalV_linFormV1 (1 : ℚ_[7]) 1 1 1 0 0 (by unfold qfPoly; ring)
  rw [show Stage2.linFormV1 (1 : ℚ_[7]) 1 1 = L1_V1_b ℚ_[7] from rfl, h0, Stage2.evalV_zero] at h
  norm_num at h

/-- Alt degree-1 base divisor `D0_altQ7 = divHom 1 L1 - RLineF ℚ_[7] 0` (avoids all 11 disks!). -/
noncomputable def D0_altQ7 : Stage2.Div ℚ_[7] :=
  Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne - RLineF ℚ_[7] 0

lemma degDiv_D0_altQ7 : Stage2.degDiv D0_altQ7 = 1 := by
  simp only [D0_altQ7, RLineF, map_sub, Stage2.degDiv_divHom, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
  norm_num

/-- Alt degree-0 base divisor `baseAltQ7 Q = [Q(0)] - D0_altQ7` (disjoint from `P0` and all `B ≠ Q`!). -/
noncomputable def baseAltQ7 (Q : Disk11) : Stage2.Div0 ℚ_[7] :=
  ⟨Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) 1 - D0_altQ7, by
    change Stage2.degDiv _ = 0
    rw [map_sub, Stage2.degDiv_single, Stage2.placeDeg_ptPlace, degDiv_D0_altQ7]; ring⟩

/-- Universal degree-0 line offset `baseOffsetQ7 = 3 • D0_altQ7 - RLineF ℚ_[7] 0` (avoids all 11 disks!). -/
noncomputable def baseOffsetQ7 : Stage2.Div0 ℚ_[7] :=
  ⟨(3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0, by
    change Stage2.degDiv _ = 0
    rw [map_sub, map_zsmul, degDiv_D0_altQ7, RLineF, map_sub, Stage2.degDiv_divHom,
      Stage2.degDiv_single, Stage2.placeDeg_ptPlace]; norm_num⟩

/-- Exact unit `uL0DivL1 = L0 / L1` satisfying `divFunc uL0DivL1 = baseAltQ7 .P0 = baseAltQ7 Q - baseDiv0Q7 Q`. -/
noncomputable def uL0DivL1 : (Stage2.QfFuncField ℚ_[7])ˣ :=
  Stage2.toFuncFieldUnit 1 (goldLine 0) (goldLine_ne_zero 0) /
  Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne

theorem divFunc_uL0DivL1_eq : Stage2.divFunc uL0DivL1 = baseAltQ7 .P0 := by
  apply Subtype.ext; change Stage2.divFuncRaw uL0DivL1 = _
  have h1 : Stage2.divFuncRaw uL0DivL1 =
      Stage2.divHom 1 (goldLine 0) (goldLine_ne_zero 0) - Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne := by
    ext v; simp only [uL0DivL1, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
  have hP0 : Stage2.ptPlace (diskParamPt .P0 0) = Stage2.Place.inf .P0 := ptPlace_diskParamPt_inf .P0
  dsimp only [baseAltQ7, D0_altQ7]
  rw [h1, RLineF, hP0, show Stage2.ptPlace (goldBasePt ℚ_[7] 0) = Stage2.Place.inf .P0 from Stage2.ptPlace_P0 ℚ_[7]]; abel

theorem baseAltQ7_sub_baseDiv0Q7 (Q : Disk11) :
    baseAltQ7 Q - baseDiv0Q7 Q = Stage2.divFunc uL0DivL1 := by
  rw [divFunc_uL0DivL1_eq]; apply Subtype.ext
  have hP0 : Stage2.ptPlace (diskParamPt .P0 0) = Stage2.Place.inf .P0 := ptPlace_diskParamPt_inf .P0
  change (Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) 1 - D0_altQ7) -
    (Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) =
    Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 - D0_altQ7
  rw [hP0]; abel

private noncomputable def uMkDivL1 (k : Fin 3) : (Stage2.QfFuncField ℚ_[7])ˣ :=
  Stage2.toFuncFieldUnit 1 (goldLine k.succ) (goldLine_ne_zero k.succ) /
  Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne

private lemma divFunc_uMkDivL1 (k : Fin 3) :
    Stage2.divFunc (uMkDivL1 k) = baseAltQ7 (basisDisk k) - WBasisQ7 k := by
  apply Subtype.ext; change Stage2.divFuncRaw (uMkDivL1 k) = _
  have h1 : Stage2.divFuncRaw (uMkDivL1 k) =
      Stage2.divHom 1 (goldLine k.succ) (goldLine_ne_zero k.succ) -
      Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne := by
    ext v; simp only [uMkDivL1, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
  have hpt : Stage2.ptPlace (goldBasePt ℚ_[7] k.succ) = Stage2.ptPlace (diskParamPt (basisDisk k) 0) := by
    fin_cases k
    · change Stage2.ptPlace (Stage2.P1_pt ℚ_[7]) = Stage2.ptPlace (diskParamPt .P1 0); rw [diskParamPt_P1_zero]
    · change Stage2.ptPlace (Stage2.P2_pt ℚ_[7]) = Stage2.ptPlace (diskParamPt .P2 0); rw [diskParamPt_P2_zero]
    · change Stage2.ptPlace (Stage2.P4_pt ℚ_[7]) = Stage2.ptPlace (diskParamPt .P4 0); rw [diskParamPt_P4_zero]
  rw [h1]; change _ = (Finsupp.single (Stage2.ptPlace (diskParamPt (basisDisk k) 0)) 1 - D0_altQ7) -
    (RLineF ℚ_[7] 0 - RLineF ℚ_[7] k.succ)
  rw [D0_altQ7, RLineF, RLineF, hpt]; abel

private lemma mapDiv_rat_pts :
    Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.Place.inf .P0) 1 ∧
    Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 ∧
    Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P2_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 ∧
    Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P3_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 ∧
    Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P4_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 ∧
    Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P5_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 ∧
    Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P6_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P6 0)) 1 ∧
    Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Stage2.H_Z ℚ) =
      (2 : ℤ) • Finsupp.single (Stage2.Place.inf .P0) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 := by
  have h0 : Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.Place.inf .P0) 1 := by
    rw [Stage2.mapDiv_ptPlace]
    have hP0 : Stage2.mapPt (algebraMap ℚ ℚ_[7]) (Stage2.P0_pt ℚ) = Stage2.P0_pt ℚ_[7] :=
      Stage2.mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩
    rw [hP0, Stage2.ptPlace_P0]
  have h1 : Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 := by rw [Stage2.mapDiv_ptPlace, diskParamPt_P1_zero, Stage2.mapPt_P1]
  have h2 : Stage2.mapDiv (algebraMap ℚ ℚ_[7]) (Finsupp.single (Stage2.ptPlace (Stage2.P2_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 := by rw [Stage2.mapDiv_ptPlace, diskParamPt_P2_zero, Stage2.mapPt_P2]
  refine ⟨h0, h1, h2,
    by rw [Stage2.mapDiv_ptPlace, diskParamPt_P3_zero, Stage2.mapPt_P3],
    by rw [Stage2.mapDiv_ptPlace, diskParamPt_P4_zero, Stage2.mapPt_P4],
    by rw [Stage2.mapDiv_ptPlace, diskParamPt_P5_zero, Stage2.mapPt_P5],
    by rw [Stage2.mapDiv_ptPlace, diskParamPt_P6_zero, Stage2.mapPt_P6], ?_⟩
  rw [Stage2.H_Z, ← Stage2.ptPlace_P0, ← Stage2.ptPlace_P1, ← Stage2.ptPlace_P2]
  simp only [map_add, map_nsmul, h0, h1, h2]; ext v; simp

private lemma linFormV1_ne_Q7 {a b c x y z : ℚ_[7]} (hQ : qfPoly x y z = 0)
    (hne : a * x + b * y + c * z ≠ 0) : Stage2.linFormV1 a b c ≠ 0 := fun h0 => by
  have h := Stage2.evalV_linFormV1 a b c x y z hQ
  rw [h0, Stage2.evalV_zero] at h; exact hne h.symm

private lemma divHom_congr_b {d : ℕ} {x1 x2 : Stage2.V d ℚ_[7]} (h : x1 = x2) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) :
    Stage2.divHom d x1 h1 = Stage2.divHom d x2 h2 := by subst h; rfl

private lemma divHom_certLineXmZ_Q7 :
    Stage2.divHom 1 (Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1))
      (linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)) =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 := by
  have hA_ne : Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) ≠ 0 :=
    linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)
  have hL : Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) = Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) certLineXmZ_V1 := by
    ext m; simp [certLineXmZ_V1, Stage2.linFormV1, Stage2.mapV, Stage2.monToV, Stage2.redMonCoeff]; split_ifs <;> simp
  have hne : certLineXmZ_V1 ≠ 0 := fun h0 => hA_ne (by rw [hL, h0, Stage2.mapV_zero])
  rw [divHom_congr_b hL hA_ne (hL ▸ hA_ne), ← Stage2.mapDiv_divHom (algebraMap ℚ ℚ_[7]) _ hne, divHom_certLineXmZ]
  rcases mapDiv_rat_pts with ⟨_, h1, _, h3, h4, h5, _, _⟩
  simp only [map_add, h1, h3, h4, h5]

private lemma divHom_certLineXmYmZ_Q7 :
    Stage2.divHom 1 (Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1))
      (linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)) =
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P6 0)) 1 := by
  have hA_ne : Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1) ≠ 0 :=
    linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)
  have hL : Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1) = Stage2.mapV 1 (algebraMap ℚ ℚ_[7]) certLineXmYmZ_V1 := by
    ext m; simp [certLineXmYmZ_V1, Stage2.linFormV1, Stage2.mapV, Stage2.monToV, Stage2.redMonCoeff]; split_ifs <;> simp
  have hne : certLineXmYmZ_V1 ≠ 0 := fun h0 => hA_ne (by rw [hL, h0, Stage2.mapV_zero])
  rw [divHom_congr_b hL hA_ne (hL ▸ hA_ne), ← Stage2.mapDiv_divHom (algebraMap ℚ ℚ_[7]) _ hne, divHom_certLineXmYmZ]
  rcases mapDiv_rat_pts with ⟨_, _, h2, h3, _, _, h6, _⟩
  simp only [map_add, map_zsmul, h2, h3, h6]

private lemma y2mXZ_Q7_ne : Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) certConicY2mXZ_V2 ≠ 0 := fun h0 => by
  have hm : Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) certConicY2mXZ_V2 = Stage2.monToV 2 0 2 0 + (-Stage2.monToV 2 1 0 1) := by
    rw [certConicY2mXZ_V2, Stage2.mapV_sub, Stage2.mapV_monToV, Stage2.mapV_monToV, sub_eq_add_neg]
  have h : Stage2.evalV 2 (Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) certConicY2mXZ_V2) 1 0 1 = -1 := by
    rw [hm, Stage2.evalV_add, show Stage2.evalV 2 (-Stage2.monToV 2 1 0 1) (1 : ℚ_[7]) 0 1 =
      -Stage2.evalV 2 (Stage2.monToV 2 1 0 1) (1 : ℚ_[7]) 0 1 by simp [Stage2.evalV],
      Stage2.evalV_monToV (by decide) 1 0 1 (by unfold qfPoly; ring),
      Stage2.evalV_monToV (by decide) 1 0 1 (by unfold qfPoly; ring)]; ring
  rw [h0, Stage2.evalV_zero] at h; norm_num at h

private lemma z2_Q7_ne : Stage2.monToV 2 0 0 2 ≠ (0 : Stage2.V 2 ℚ_[7]) := fun h0 => by
  have hm := Stage2.evalV_monToV (R := ℚ_[7]) (by decide : 0 + 0 + 2 = 2) (1 : ℚ_[7]) 0 1 (by unfold qfPoly; ring)
  rw [h0, Stage2.evalV_zero] at hm; norm_num at hm

private noncomputable def u5Q7_b : (Stage2.QfFuncField ℚ_[7])ˣ :=
  Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) certConicY2mXZ_V2) y2mXZ_Q7_ne /
  Stage2.toFuncFieldUnit 2 (Stage2.monToV 2 0 0 2) z2_Q7_ne

private noncomputable def u3Q7_b : (Stage2.QfFuncField ℚ_[7])ˣ :=
  Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1))
    (linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)) /
  Stage2.toFuncFieldUnit 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero

private noncomputable def u6Q7_b : (Stage2.QfFuncField ℚ_[7])ˣ :=
  Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1))
    (linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)) /
  Stage2.toFuncFieldUnit 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero

private lemma divHom_Z_V1_pts :
    Stage2.divHom 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero =
      (2 : ℤ) • Finsupp.single (Stage2.Place.inf .P0) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 := by
  rw [divHom_Z_V1, Stage2.H_Z, ← Stage2.ptPlace_P0, ← Stage2.ptPlace_P1, ← Stage2.ptPlace_P2,
    ← diskParamPt_P1_zero, ← diskParamPt_P2_zero]
  ext v; simp [Stage2.ptPlace_P0]

private lemma divFunc_u5Q7_b :
    Stage2.divFunc u5Q7_b = baseDiv0Q7 .P5 + (4 : ℤ) • baseDiv0Q7 .P4 - (2 : ℤ) • baseDiv0Q7 .P1 - (2 : ℤ) • baseDiv0Q7 .P2 := by
  have hB1 : Stage2.toFuncFieldUnit 2 (Stage2.monToV 2 0 0 2) z2_Q7_ne = 1 := by
    ext; rw [Stage2.toFuncFieldUnit, Units.val_mk0, Units.val_one, Stage2.toFuncField_eq_evalV,
      Stage2.mapV_monToV, Stage2.evalV_monToV (by decide : 0 + 0 + 2 = 2) _ _ _ (Stage2.qfPoly_affXK_affYK ℚ_[7])]; ring
  have hC_ne : certConicY2mXZ_V2 ≠ 0 := fun h0 => y2mXZ_Q7_ne (by rw [h0, Stage2.mapV_zero])
  apply Subtype.ext; change Stage2.divFuncRaw u5Q7_b = _
  have hu : Stage2.divFuncRaw u5Q7_b =
      Stage2.divHom 2 (Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) certConicY2mXZ_V2) y2mXZ_Q7_ne - (2 : ℕ) • Stage2.H_Z ℚ_[7] := by
    have hu1 : u5Q7_b = Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) certConicY2mXZ_V2) y2mXZ_Q7_ne := by
      dsimp only [u5Q7_b]; rw [div_eq_mul_inv, hB1, inv_one, mul_one]
    rw [hu1]; ext v; simp only [Stage2.divHom, Finsupp.sub_apply, Finsupp.add_apply]; ring
  rw [hu, ← Stage2.mapDiv_divHom (algebraMap ℚ ℚ_[7]) _ hC_ne, divHom_certConicY2mXZ]
  rcases mapDiv_rat_pts with ⟨h0, _, _, _, h4, h5, _, _⟩
  have hHZ : Stage2.H_Z ℚ_[7] = (2 : ℤ) • Finsupp.single (Stage2.Place.inf .P0) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 + Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 := by
    rw [Stage2.H_Z, ← ptPlace_diskParamPt_inf .P1, ← ptPlace_diskParamPt_inf .P2]; rfl
  simp only [map_add, map_zsmul, h0, h4, h5, hHZ]
  ext v; simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, baseDiv0Q7,
    Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]; ring

private lemma divFunc_u3Q7_b :
    Stage2.divFunc u3Q7_b = baseDiv0Q7 .P3 + baseDiv0Q7 .P4 + baseDiv0Q7 .P5 - baseDiv0Q7 .P2 := by
  apply Subtype.ext; change Stage2.divFuncRaw u3Q7_b = _
  have hu : Stage2.divFuncRaw u3Q7_b =
      Stage2.divHom 1 (Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1))
        (linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)) -
      Stage2.divHom 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero := by
    ext v; simp only [u3Q7_b, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
  rw [hu, divHom_certLineXmZ_Q7, divHom_Z_V1_pts]
  ext v; simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, baseDiv0Q7,
    Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

private lemma divFunc_u6Q7_b :
    Stage2.divFunc u6Q7_b = baseDiv0Q7 .P6 + baseDiv0Q7 .P3 + baseDiv0Q7 .P2 - baseDiv0Q7 .P1 := by
  apply Subtype.ext; change Stage2.divFuncRaw u6Q7_b = _
  have hu : Stage2.divFuncRaw u6Q7_b =
      Stage2.divHom 1 (Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1))
        (linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)) -
      Stage2.divHom 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero := by
    ext v; simp only [u6Q7_b, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
  rw [hu, divHom_certLineXmYmZ_Q7, divHom_Z_V1_pts]
  ext v; simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, baseDiv0Q7,
    Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

/-- Integer Mordell–Weil basis coordinates `aRatInt Q` for rational disks `P0..P6`. -/
def aRatInt : Disk11 → Fin 3 → ℤ
  | .P0 => ![0, 0, 0]
  | .P1 => ![1, 0, 0]
  | .P2 => ![0, 1, 0]
  | .P3 => ![-2, -1, 3]
  | .P4 => ![0, 0, 1]
  | .P5 => ![2, 2, -4]
  | .P6 => ![3, 0, -3]
  | _ => ![0, 0, 0]

/-- Exact rational `wAltQ7 Q` unit satisfying `baseAltQ7 Q = ∑ k, aRatInt Q k • WBasisQ7 k + divFunc (wAltQ7 Q)`. -/
noncomputable def wAltQ7 : Disk11 → (Stage2.QfFuncField ℚ_[7])ˣ
  | .P0 => uL0DivL1
  | .P1 => uMkDivL1 0
  | .P2 => uMkDivL1 1
  | .P4 => uMkDivL1 2
  | .P5 => u5Q7_b * uL0DivL1 * (uMkDivL1 0) ^ (2 : ℕ) * (uMkDivL1 1) ^ (2 : ℕ) * ((uMkDivL1 2) ^ (4 : ℕ))⁻¹
  | .P3 => u3Q7_b * u5Q7_b⁻¹ * uL0DivL1 * (uMkDivL1 2) ^ (3 : ℕ) * ((uMkDivL1 0) ^ (2 : ℕ))⁻¹ * (uMkDivL1 1)⁻¹
  | .P6 => u6Q7_b * u5Q7_b * u3Q7_b⁻¹ * uL0DivL1 * (uMkDivL1 0) ^ (3 : ℕ) * ((uMkDivL1 2) ^ (3 : ℕ))⁻¹
  | _ => 1

/-- Predicate for the 7 rational residue disks. -/
def IsRatDisk (Q : Disk11) : Prop :=
  Q = .P0 ∨ Q = .P1 ∨ Q = .P2 ∨ Q = .P3 ∨ Q = .P4 ∨ Q = .P5 ∨ Q = .P6

private lemma divFuncRaw_pow (u : (Stage2.QfFuncField ℚ_[7])ˣ) (n : ℕ) :
    Stage2.divFuncRaw (u ^ n) = (n : ℤ) • Stage2.divFuncRaw u := by
  induction n with
  | zero => simp [Stage2.divFuncRaw_one]
  | succ k ih =>
    rw [pow_succ, Stage2.divFuncRaw_mul, ih]
    ext v; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_succ]; ring

theorem baseAltQ7_rat_decomp (Q : Disk11) (hQ : IsRatDisk Q) :
    baseAltQ7 Q = (∑ k : Fin 3, aRatInt Q k • WBasisQ7 k) + Stage2.divFunc (wAltQ7 Q) := by
  have hs : ∀ D : Disk11, baseDiv0Q7 D = baseAltQ7 D - baseAltQ7 .P0 := fun D => by
    have h := baseAltQ7_sub_baseDiv0Q7 D; rw [divFunc_uL0DivL1_eq] at h
    exact eq_sub_of_add_eq (by rw [← h]; abel)
  have h5 : baseAltQ7 .P5 = (2 : ℤ) • WBasisQ7 0 + (2 : ℤ) • WBasisQ7 1 - (4 : ℤ) • WBasisQ7 2 +
      Stage2.divFunc (wAltQ7 .P5) := by
    have hd : Stage2.divFunc (wAltQ7 .P5) =
        Stage2.divFunc u5Q7_b + Stage2.divFunc uL0DivL1 + (2 : ℤ) • Stage2.divFunc (uMkDivL1 0) +
        (2 : ℤ) • Stage2.divFunc (uMkDivL1 1) - (4 : ℤ) • Stage2.divFunc (uMkDivL1 2) := by
      apply Subtype.ext
      simp only [wAltQ7, Stage2.divFunc, Stage2.divFuncRaw_mul, Stage2.divFuncRaw_inv,
        divFuncRaw_pow, AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul]
      ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [hd, divFunc_u5Q7_b, divFunc_uL0DivL1_eq, divFunc_uMkDivL1 0, divFunc_uMkDivL1 1, divFunc_uMkDivL1 2,
      hs .P5, hs .P4, hs .P1, hs .P2]
    apply Subtype.ext; ext v
    simp only [basisDisk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul,
      Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  have h3 : baseAltQ7 .P3 = (-2 : ℤ) • WBasisQ7 0 - WBasisQ7 1 + (3 : ℤ) • WBasisQ7 2 +
      Stage2.divFunc (wAltQ7 .P3) := by
    have hd : Stage2.divFunc (wAltQ7 .P3) =
        Stage2.divFunc u3Q7_b - Stage2.divFunc u5Q7_b + Stage2.divFunc uL0DivL1 +
        (3 : ℤ) • Stage2.divFunc (uMkDivL1 2) - (2 : ℤ) • Stage2.divFunc (uMkDivL1 0) -
        Stage2.divFunc (uMkDivL1 1) := by
      apply Subtype.ext
      simp only [wAltQ7, Stage2.divFunc, Stage2.divFuncRaw_mul, Stage2.divFuncRaw_inv,
        divFuncRaw_pow, AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul]
      ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [hd, divFunc_u3Q7_b, divFunc_u5Q7_b, divFunc_uL0DivL1_eq, divFunc_uMkDivL1 0, divFunc_uMkDivL1 1,
      divFunc_uMkDivL1 2, hs .P3, hs .P4, hs .P5, hs .P2, hs .P1]
    apply Subtype.ext; ext v
    simp only [basisDisk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul,
      Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  have h6 : baseAltQ7 .P6 = (3 : ℤ) • WBasisQ7 0 - (3 : ℤ) • WBasisQ7 2 + Stage2.divFunc (wAltQ7 .P6) := by
    have hd : Stage2.divFunc (wAltQ7 .P6) =
        Stage2.divFunc u6Q7_b + Stage2.divFunc u5Q7_b - Stage2.divFunc u3Q7_b +
        Stage2.divFunc uL0DivL1 + (3 : ℤ) • Stage2.divFunc (uMkDivL1 0) -
        (3 : ℤ) • Stage2.divFunc (uMkDivL1 2) := by
      apply Subtype.ext
      simp only [wAltQ7, Stage2.divFunc, Stage2.divFuncRaw_mul, Stage2.divFuncRaw_inv,
        divFuncRaw_pow, AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul]
      ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [hd, divFunc_u6Q7_b, divFunc_u5Q7_b, divFunc_u3Q7_b, divFunc_uL0DivL1_eq, divFunc_uMkDivL1 0,
      divFunc_uMkDivL1 2, hs .P6, hs .P3, hs .P2, hs .P1, hs .P4, hs .P5]
    apply Subtype.ext; ext v
    simp only [basisDisk, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul,
      Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Fin.sum_univ_three]; simp [aRatInt, wAltQ7, divFunc_uL0DivL1_eq]
  · rw [Fin.sum_univ_three]; simp only [aRatInt, wAltQ7, divFunc_uMkDivL1 0, basisDisk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      one_zsmul, zero_zsmul, add_zero]; abel
  · rw [Fin.sum_univ_three]; simp only [aRatInt, wAltQ7, divFunc_uMkDivL1 1, basisDisk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      one_zsmul, zero_zsmul, zero_add, add_zero]; abel
  · rw [Fin.sum_univ_three]; simp only [aRatInt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [h3]; abel
  · rw [Fin.sum_univ_three]; simp only [aRatInt, wAltQ7, divFunc_uMkDivL1 2, basisDisk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      one_zsmul, zero_zsmul, zero_add]; abel
  · rw [Fin.sum_univ_three]; simp only [aRatInt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [h5]; abel
  · rw [Fin.sum_univ_three]; simp only [aRatInt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_zsmul, add_zero]; rw [h6]; abel

/-- Fast list coordinate triples `(x9L, y9L, z9L)` for all 11 disks. -/
def coords9L (Q : Disk11) : List ℕ × List ℕ × List ℕ :=
  let w := w9List Q
  match Q with
  | .P0 => ([1], [0, 1], w) | .P1 => (w, [1], [0, 1]) | .P2 => ([1], [1, 1], w)
  | .P3 => ([1], [0, 1], w) | .P4 => ([1], [1, 1], w) | .P5 => ([1], [16806, 1], w)
  | .P6 => ([1], w, [13446, 1]) | .V0 => ([1], [0, 1], w) | .V1 => ([1], [0, 1], w)
  | .V2 => ([1], [3, 1], w) | .V3 => ([1], [6, 1], w)

lemma ofList9_coords9L (Q : Disk11) :
    ofList9 (coords9L Q).1 = (coordsN9 Q).1 ∧
    ofList9 (coords9L Q).2.1 = (coordsN9 Q).2.1 ∧
    ofList9 (coords9L Q).2.2 = (coordsN9 Q).2.2 := by
  cases Q <;> refine ⟨?_, ?_, ?_⟩ <;> (apply ModSerN.ext; funext i; fin_cases i <;> rfl)

/-- Fast list numerator/denominator of `wAltQ7 Q` on disk `B`. -/
def wAlt9LNum (Q B : Disk11) : List ℕ :=
  let c := coords9L B; let x := c.1; let y := c.2.1; let z := c.2.2
  let l0 := add9L y (scale9L 3 z)
  let m1 := sub9L x (scale9L 3 z); let m2 := add9L (sub9L x y) z; let m4 := sub9L (add9L x y) (scale9L 2 z)
  let xz := sub9L x z; let xyz := sub9L (sub9L x y) z; let y2 := sub9L (mul9L y y) (mul9L x z)
  match Q with
  | .P0 => l0 | .P1 => m1 | .P2 => m2 | .P4 => m4
  | .P5 => mul9L (mul9L (mul9L y2 l0) (mul9L m1 m1)) (mul9L m2 m2)
  | .P3 => mul9L (mul9L (mul9L xz z) l0) (mul9L (mul9L m4 m4) m4)
  | .P6 => mul9L (mul9L (mul9L xyz y2) l0) (mul9L (mul9L m1 m1) m1)
  | _ => [1]

def wAlt9LDen (Q B : Disk11) : List ℕ :=
  let c := coords9L B; let x := c.1; let y := c.2.1; let z := c.2.2
  let l1 := add9L (add9L x y) z
  let m1 := sub9L x (scale9L 3 z); let m2 := add9L (sub9L x y) z; let m4 := sub9L (add9L x y) (scale9L 2 z)
  let xz := sub9L x z; let y2 := sub9L (mul9L y y) (mul9L x z)
  let z2 := mul9L z z; let m4_2 := mul9L m4 m4
  match Q with
  | .P0 | .P1 | .P2 | .P4 => l1
  | .P5 => mul9L (mul9L z2 l1) (mul9L m4_2 m4_2)
  | .P3 => mul9L (mul9L (mul9L y2 l1) (mul9L m1 m1)) m2
  | .P6 => mul9L (mul9L (mul9L z2 xz) l1) (mul9L m4_2 m4)
  | _ => [1]

noncomputable def wAltPSNum (Q B : Disk11) : PowerSeries ℤ_[7] :=
  let S := diskSpec B; let l0 := S.yPS + 3 * S.zPS
  let m1 := S.xPS - 3 * S.zPS; let m2 := S.xPS - S.yPS + S.zPS; let m4 := S.xPS + S.yPS - 2 * S.zPS
  let xz := S.xPS - S.zPS; let xyz := S.xPS - S.yPS - S.zPS; let y2 := S.yPS ^ 2 - S.xPS * S.zPS
  match Q with
  | .P0 => l0 | .P1 => m1 | .P2 => m2 | .P4 => m4
  | .P5 => y2 * l0 * m1 ^ 2 * m2 ^ 2
  | .P3 => xz * S.zPS * l0 * m4 ^ 3
  | .P6 => xyz * y2 * l0 * m1 ^ 3
  | _ => 1

noncomputable def wAltPSDen (Q B : Disk11) : PowerSeries ℤ_[7] :=
  let S := diskSpec B; let l1 := S.xPS + S.yPS + S.zPS
  let m1 := S.xPS - 3 * S.zPS; let m2 := S.xPS - S.yPS + S.zPS; let m4 := S.xPS + S.yPS - 2 * S.zPS
  let xz := S.xPS - S.zPS; let y2 := S.yPS ^ 2 - S.xPS * S.zPS
  match Q with
  | .P0 | .P1 | .P2 | .P4 => l1
  | .P5 => S.zPS ^ 2 * l1 * m4 ^ 4
  | .P3 => y2 * l1 * m1 ^ 2 * m2
  | .P6 => S.zPS ^ 2 * xz * l1 * m4 ^ 3
  | _ => 1

def wAltOrd : Disk11 → Disk11 → ℕ
  | .P3, .P0 => 3 | .P3, .P1 => 2 | .P3, .P2 => 1 | .P3, .P4 => 4 | .P3, .P5 => 1
  | .P5, .P0 => 4 | .P5, .P1 => 2 | .P5, .P2 => 2 | .P5, .P4 => 4
  | .P6, .P0 => 4 | .P6, .P1 => 3 | .P6, .P2 => 2 | .P6, .P3 => 1 | .P6, .P4 => 4 | .P6, .P5 => 1
  | _, _ => 0

lemma wAltOrd_le_four (Q B : Disk11) : wAltOrd Q B ≤ 4 := by cases Q <;> cases B <;> decide

lemma toModSerN9_wAlt (Q B : Disk11) :
    toModSerN 9 (wAltPSNum Q B) = ofList9 (wAlt9LNum Q B) ∧
    toModSerN 9 (wAltPSDen Q B) = ofList9 (wAlt9LDen Q B) := by
  rcases toModSerN9_coords B with ⟨hx, hy, hz⟩
  rcases ofList9_coords9L B with ⟨lx, ly, lz⟩
  rw [← lx] at hx; rw [← ly] at hy; rw [← lz] at hz
  have h1 : ofList9 [1] = (1 : ModSerN 9) := by apply ModSerN.ext; funext i; fin_cases i <;> rfl
  have hp3 : ∀ x : ModSerN 9, x ^ 3 = x * x * x := fun x => by ring
  have hp4 : ∀ x : ModSerN 9, x ^ 4 = (x * x) * (x * x) := fun x => by ring
  cases Q <;> (
    unfold wAltPSNum wAltPSDen wAlt9LNum wAlt9LDen
    dsimp only
    constructor <;>
      simp only [ofList9_add, ofList9_sub, ofList9_scale, ofList9_mul, Nat.cast_ofNat, h1,
        map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hx, hy, hz, pow_two, hp3, hp4])

private lemma ptLaurentEmb_wAltQ7 (Q : Disk11) (hQ : IsRatDisk Q) (B : Disk11) (m : ℤ_[7]) :
    ptLaurentEmb B m (wAltQ7 Q).val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (wAltPSNum Q B))) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (wAltPSDen Q B))) := by
  let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
    (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp ((PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])).comp (shiftPS m))
  have hL1_map : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (L1_V1_b ℤ_[7]) = L1_V1_b ℚ_[7] := by
    ext t; simp [L1_V1_b, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
  have hL0 : ptLaurentEmb B m uL0DivL1.val = ψ ((diskSpec B).yPS + 3 * (diskSpec B).zPS) / ψ ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS) := by
    have hG0 : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (goldLine 0) = goldLine (R := ℚ_[7]) 0 := by
      ext t; simp [goldLine, Stage2.mapV]
    have h1 := ptLaurentEmb_toFuncField_div_Z7 B m 1 (goldLine (R := ℤ_[7]) 0) (L1_V1_b ℤ_[7])
      (hG0.symm ▸ goldLine_ne_zero (F := ℚ_[7]) 0) (hL1_map.symm ▸ L1_V1_Q7_ne)
    have hu : uL0DivL1 = Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (goldLine 0)) (hG0.symm ▸ goldLine_ne_zero 0) /
        Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (L1_V1_b ℤ_[7])) (hL1_map.symm ▸ L1_V1_Q7_ne) := by
      ext; simp only [uL0DivL1, Stage2.toFuncFieldUnit, Units.val_div_eq_div_val, Units.val_mk0, hG0, hL1_map]
    rw [hu, h1, ← goldLinePS_eq_evalV_PS 0 B, L1_V1_b, evalV_PS_linFormV1]; simp [ψ, goldLinePS]
  have hMk : ∀ k : Fin 3, ptLaurentEmb B m (uMkDivL1 k).val =
      ψ (goldLinePS k.succ B) / ψ ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS) := fun k => by
    have hGk : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (goldLine k.succ) = goldLine (R := ℚ_[7]) k.succ := by
      ext t; simp [goldLine, Stage2.mapV]
    have h1 := ptLaurentEmb_toFuncField_div_Z7 B m 1 (goldLine (R := ℤ_[7]) k.succ) (L1_V1_b ℤ_[7])
      (hGk.symm ▸ goldLine_ne_zero (F := ℚ_[7]) k.succ) (hL1_map.symm ▸ L1_V1_Q7_ne)
    have hu : uMkDivL1 k = Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (goldLine k.succ)) (hGk.symm ▸ goldLine_ne_zero k.succ) /
        Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (L1_V1_b ℤ_[7])) (hL1_map.symm ▸ L1_V1_Q7_ne) := by
      ext; simp only [uMkDivL1, Stage2.toFuncFieldUnit, Units.val_div_eq_div_val, Units.val_mk0, hGk, hL1_map]
    rw [hu, h1, ← goldLinePS_eq_evalV_PS k.succ B, L1_V1_b, evalV_PS_linFormV1]; simp [ψ]
  have hu5 : ptLaurentEmb B m u5Q7_b.val =
      ψ ((diskSpec B).yPS ^ 2 - (diskSpec B).xPS * (diskSpec B).zPS) / ψ ((diskSpec B).zPS ^ 2) := by
    let A : Stage2.V 2 ℤ_[7] := Stage2.monToV 2 0 2 0 - Stage2.monToV 2 1 0 1
    let C : Stage2.V 2 ℤ_[7] := Stage2.monToV 2 0 0 2
    have hA_eq : Stage2.mapV 2 (algebraMap ℚ ℚ_[7]) certConicY2mXZ_V2 = Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) A := by
      simp [A, certConicY2mXZ_V2, Stage2.mapV_sub, Stage2.mapV_monToV]
    have hC_eq : (Stage2.monToV 2 0 0 2 : Stage2.V 2 ℚ_[7]) = Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) C := by
      simp [C, Stage2.mapV_monToV]
    have hu : u5Q7_b = Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) A) (hA_eq ▸ y2mXZ_Q7_ne) /
        Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) C) (hC_eq ▸ z2_Q7_ne) := by
      ext; simp only [u5Q7_b, Stage2.toFuncFieldUnit, Units.val_div_eq_div_val, Units.val_mk0, hA_eq, hC_eq]
    rw [hu, ptLaurentEmb_toFuncField_div_Z7]
    have hA_ps : evalV_PS 2 A B = (diskSpec B).yPS ^ 2 - (diskSpec B).xPS * (diskSpec B).zPS := by
      unfold evalV_PS A
      rw [Stage2.mapV_sub, Stage2.mapV_monToV, Stage2.mapV_monToV, sub_eq_add_neg, Stage2.evalV_add,
        show Stage2.evalV 2 (-Stage2.monToV 2 1 0 1) (diskSpec B).xPS (diskSpec B).yPS (diskSpec B).zPS =
          -Stage2.evalV 2 (Stage2.monToV 2 1 0 1) (diskSpec B).xPS (diskSpec B).yPS (diskSpec B).zPS by simp [Stage2.evalV],
        Stage2.evalV_monToV (by decide) _ _ _ (diskSpec B).qfPoly_PS,
        Stage2.evalV_monToV (by decide) _ _ _ (diskSpec B).qfPoly_PS]; ring
    have hC_ps : evalV_PS 2 C B = (diskSpec B).zPS ^ 2 := by
      unfold evalV_PS C; rw [Stage2.mapV_monToV, Stage2.evalV_monToV (by decide) _ _ _ (diskSpec B).qfPoly_PS]; ring
    rw [hA_ps, hC_ps]; rfl
  have hu3 : ptLaurentEmb B m u3Q7_b.val = ψ ((diskSpec B).xPS - (diskSpec B).zPS) / ψ (diskSpec B).zPS := by
    let A : Stage2.V 1 ℤ_[7] := Stage2.linFormV1 1 0 (-1); let C : Stage2.V 1 ℤ_[7] := Stage2.linFormV1 0 0 1
    have hA_eq : Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) = Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) A := by
      ext t; simp [A, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
    have hC_eq : Z_V1 ℚ_[7] = Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) C := by
      ext t; simp [C, Z_V1, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
    have hA_ne : Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) ≠ 0 :=
      linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)
    have hu : u3Q7_b = Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) A) (hA_eq ▸ hA_ne) /
        Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) C) (hC_eq ▸ Z_V1_Q7_ne_zero) := by
      ext; simp only [u3Q7_b, Stage2.toFuncFieldUnit, Units.val_div_eq_div_val, Units.val_mk0, hA_eq, hC_eq]
    rw [hu, ptLaurentEmb_toFuncField_div_Z7, evalV_PS_linFormV1, evalV_PS_linFormV1]
    simp only [ψ, RingHom.comp_apply, map_one, map_zero, map_neg, one_mul, zero_mul, add_zero, zero_add, sub_eq_add_neg, neg_mul]
  have hu6 : ptLaurentEmb B m u6Q7_b.val = ψ ((diskSpec B).xPS - (diskSpec B).yPS - (diskSpec B).zPS) / ψ (diskSpec B).zPS := by
    let A : Stage2.V 1 ℤ_[7] := Stage2.linFormV1 1 (-1) (-1); let C : Stage2.V 1 ℤ_[7] := Stage2.linFormV1 0 0 1
    have hA_eq : Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1) = Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) A := by
      ext t; simp [A, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
    have hC_eq : Z_V1 ℚ_[7] = Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) C := by
      ext t; simp [C, Z_V1, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
    have hA_ne : Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1) ≠ 0 :=
      linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)
    have hu : u6Q7_b = Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) A) (hA_eq ▸ hA_ne) /
        Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) C) (hC_eq ▸ Z_V1_Q7_ne_zero) := by
      ext; simp only [u6Q7_b, Stage2.toFuncFieldUnit, Units.val_div_eq_div_val, Units.val_mk0, hA_eq, hC_eq]
    rw [hu, ptLaurentEmb_toFuncField_div_Z7, evalV_PS_linFormV1, evalV_PS_linFormV1]
    simp only [ψ, RingHom.comp_apply, map_one, map_zero, map_neg, one_mul, zero_mul, zero_add, sub_eq_add_neg, neg_mul]
  have hL1_ne : ψ ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS) ≠ 0 := by
    intro h0
    have hc := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff ((0 : ℕ) : ℤ)) h0
    rw [HahnSeries.coeff_zero] at hc
    change (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
      (shiftPS m ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS)))).coeff ((0 : ℕ) : ℤ) = 0 at hc
    rw [ofPS_coeff_nat, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPS] at hc
    have hz : evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS) = 0 :=
      PadicInt.coe_eq_zero.mp hc
    have hm := congrArg PadicInt.toZMod hz
    rw [toZMod_evalPS, map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)] at hm
    rcases toModSerN9_coords B with ⟨hx, hy, hz'⟩
    have h0' : PadicInt.toZModPow 5 (PowerSeries.coeff 0 ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS)) =
        ((coordsN9 B).1 + (coordsN9 B).2.1 + (coordsN9 B).2.2).coeff ⟨0, by omega⟩ :=
      congrArg (fun s : ModSerN 9 => s.coeff ⟨0, by omega⟩) (by rw [map_add, map_add, hx, hy, hz'] :
        toModSerN 9 ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS) = _)
    rw [h0'] at hm
    cases B <;> exact (by decide : ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) _ ≠ 0) hm
  have hz_ne : ψ (diskSpec B).zPS ≠ 0 := disk_zPS_shift_Q7_ne_zero B m
  have hnum_ne : ∀ (u : (Stage2.QfFuncField ℚ_[7])ˣ) (a b : LaurentSeries ℚ_[7]),
      ptLaurentEmb B m u.val = a / b → a ≠ 0 := fun u a b heq ha =>
    u.ne_zero ((ptLaurentEmb B m).injective (by rw [heq, ha, zero_div, map_zero]))
  have hM0 : ptLaurentEmb B m (uMkDivL1 0).val =
      ψ ((diskSpec B).xPS - 3 * (diskSpec B).zPS) / ψ ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS) := by
    simpa [goldLinePS] using hMk 0
  have hM1 : ptLaurentEmb B m (uMkDivL1 1).val =
      ψ ((diskSpec B).xPS - (diskSpec B).yPS + (diskSpec B).zPS) / ψ ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS) := by
    simpa [goldLinePS] using hMk 1
  have hM2 : ptLaurentEmb B m (uMkDivL1 2).val =
      ψ ((diskSpec B).xPS + (diskSpec B).yPS - 2 * (diskSpec B).zPS) / ψ ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS) := by
    simpa [goldLinePS] using hMk 2
  have hm1_ne : ψ ((diskSpec B).xPS - 3 * (diskSpec B).zPS) ≠ 0 := hnum_ne _ _ _ hM0
  have hm2_ne : ψ ((diskSpec B).xPS - (diskSpec B).yPS + (diskSpec B).zPS) ≠ 0 := hnum_ne _ _ _ hM1
  have hm4_ne : ψ ((diskSpec B).xPS + (diskSpec B).yPS - 2 * (diskSpec B).zPS) ≠ 0 := hnum_ne _ _ _ hM2
  have hy2_ne : ψ ((diskSpec B).yPS ^ 2 - (diskSpec B).xPS * (diskSpec B).zPS) ≠ 0 := hnum_ne _ _ _ hu5
  have hxz_ne : ψ ((diskSpec B).xPS - (diskSpec B).zPS) ≠ 0 := hnum_ne _ _ _ hu3
  change ptLaurentEmb B m (wAltQ7 Q).val = ψ (wAltPSNum Q B) / ψ (wAltPSDen Q B)
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hL0
  · exact hM0
  · exact hM1
  · unfold wAltQ7 wAltPSNum wAltPSDen
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      map_mul, map_inv₀, map_pow, hu3, hu5, hL0, hM0, hM1, hM2]
    field_simp [hL1_ne, hz_ne, hm1_ne, hm2_ne, hy2_ne]
  · exact hM2
  · unfold wAltQ7 wAltPSNum wAltPSDen
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      map_mul, map_inv₀, map_pow, hu5, hL0, hM0, hM1, hM2]
    field_simp [hL1_ne, hz_ne, hm4_ne]
  · unfold wAltQ7 wAltPSNum wAltPSDen
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      map_mul, map_inv₀, map_pow, hu6, hu5, hu3, hL0, hM0, hM2]
    field_simp [hL1_ne, hz_ne, hm4_ne, hxz_ne]

private lemma wAlt_van_facts :
    (PowerSeries.X ^ 2 ∣ (diskSpec .P0).zPS) ∧
    (PowerSeries.X ^ 1 ∣ ((diskSpec .P0).yPS + 3 * (diskSpec .P0).zPS)) ∧
    (PowerSeries.X ^ 3 ∣ ((diskSpec .P0).yPS ^ 2 - (diskSpec .P0).xPS * (diskSpec .P0).zPS)) ∧
    (PowerSeries.X ^ 1 ∣ (diskSpec .P1).zPS) ∧
    (PowerSeries.X ^ 1 ∣ ((diskSpec .P1).xPS - 3 * (diskSpec .P1).zPS)) ∧
    (PowerSeries.X ^ 1 ∣ ((diskSpec .P1).xPS - (diskSpec .P1).zPS)) ∧
    (PowerSeries.X ^ 1 ∣ (diskSpec .P2).zPS) ∧
    (PowerSeries.X ^ 1 ∣ ((diskSpec .P2).xPS - (diskSpec .P2).yPS + (diskSpec .P2).zPS)) ∧
    (PowerSeries.X ^ 2 ∣ ((diskSpec .P2).xPS - (diskSpec .P2).yPS - (diskSpec .P2).zPS)) ∧
    (PowerSeries.X ^ 1 ∣ ((diskSpec .P3).xPS - (diskSpec .P3).zPS)) ∧
    (PowerSeries.X ^ 1 ∣ ((diskSpec .P3).xPS - (diskSpec .P3).yPS - (diskSpec .P3).zPS)) ∧
    (PowerSeries.X ^ 1 ∣ ((diskSpec .P4).xPS + (diskSpec .P4).yPS - 2 * (diskSpec .P4).zPS)) ∧
    (PowerSeries.X ^ 1 ∣ ((diskSpec .P4).xPS - (diskSpec .P4).zPS)) ∧
    (PowerSeries.X ^ 4 ∣ ((diskSpec .P4).yPS ^ 2 - (diskSpec .P4).xPS * (diskSpec .P4).zPS)) ∧
    (PowerSeries.X ^ 1 ∣ ((diskSpec .P5).xPS - (diskSpec .P5).zPS)) ∧
    (PowerSeries.X ^ 1 ∣ ((diskSpec .P5).yPS ^ 2 - (diskSpec .P5).xPS * (diskSpec .P5).zPS)) := by
  have hX1 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 0 f = 0 → PowerSeries.X ^ 1 ∣ f := fun f h0 => by
    rw [pow_one]; exact ⟨divXPowPS 1 f (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; exact h0),
      by simpa using eq_X_pow_mul_divXPowPS 1 f _⟩
  have hX2 : ∀ f : PowerSeries ℤ_[7], PowerSeries.coeff 0 f = 0 → PowerSeries.coeff 1 f = 0 →
      PowerSeries.X ^ 2 ∣ f := fun f h0 h1 =>
    ⟨divXPowPS 2 f (fun j hj => by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · exact h0
      · exact h1), eq_X_pow_mul_divXPowPS 2 f _⟩
  have hP0_z : PowerSeries.X ^ 2 ∣ (diskSpec .P0).zPS := hX2 _ coeff_P0_zPS.1 coeff_P0_zPS.2.1
  have hP0_y : PowerSeries.X ^ 1 ∣ (diskSpec .P0).yPS := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
  have hP0_l0 : PowerSeries.X ^ 1 ∣ ((diskSpec .P0).yPS + 3 * (diskSpec .P0).zPS) :=
    dvd_add hP0_y (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by decide : 1 ≤ 2)) hP0_z) 3)
  have hP0_y2 : PowerSeries.X ^ 3 ∣ ((diskSpec .P0).yPS ^ 2 - (diskSpec .P0).xPS * (diskSpec .P0).zPS) := by
    have hQ0 := (diskSpec .P0).qfPoly_PS
    have hx : (diskSpec .P0).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
    rw [hx] at hQ0 ⊢
    have hrew : (diskSpec .P0).yPS ^ 2 - 1 * (diskSpec .P0).zPS =
        -3 * (diskSpec .P0).zPS ^ 2 + (diskSpec .P0).yPS ^ 3 + 2 * (diskSpec .P0).yPS * (diskSpec .P0).zPS ^ 2 +
        (diskSpec .P0).zPS ^ 3 + (diskSpec .P0).yPS ^ 2 * (diskSpec .P0).zPS ^ 2 -
        3 * (diskSpec .P0).yPS * (diskSpec .P0).zPS ^ 3 + (diskSpec .P0).zPS ^ 4 := by
      unfold qfPoly at hQ0; linear_combination -hQ0
    rw [hrew]
    have hz3 : PowerSeries.X ^ 3 ∣ (diskSpec .P0).zPS ^ 2 :=
      dvd_trans (pow_dvd_pow _ (by decide : 3 ≤ 4)) (by simpa [← pow_mul] using pow_dvd_pow_of_dvd hP0_z 2)
    have hy3 : PowerSeries.X ^ 3 ∣ (diskSpec .P0).yPS ^ 3 := by simpa [← pow_mul] using pow_dvd_pow_of_dvd hP0_y 3
    exact dvd_add (dvd_sub (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hz3 _) hy3)
      (dvd_mul_of_dvd_right hz3 _)) (dvd_trans hz3 ⟨(diskSpec .P0).zPS, by ring⟩))
      (dvd_mul_of_dvd_right hz3 _)) (dvd_mul_of_dvd_right (dvd_trans hz3 ⟨(diskSpec .P0).zPS, by ring⟩) _))
      (dvd_trans hz3 ⟨(diskSpec .P0).zPS ^ 2, by ring⟩)
  have hP1_z : PowerSeries.X ^ 1 ∣ (diskSpec .P1).zPS := by simp [diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW]
  have hP1_x : PowerSeries.X ^ 1 ∣ (diskSpec .P1).xPS := hX1 _ (by rw [(diskSpec .P1).coeff0_coords.1]; rfl)
  have hP2_z : PowerSeries.X ^ 1 ∣ (diskSpec .P2).zPS := hX1 _ (by rw [(diskSpec .P2).coeff0_coords.2.2]; rfl)
  have hP2_xy : PowerSeries.X ^ 1 ∣ ((diskSpec .P2).xPS - (diskSpec .P2).yPS) := by
    have hx : (diskSpec .P2).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
    have hy : (diskSpec .P2).yPS = 1 + PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
    rw [hx, hy]; exact ⟨-1, by ring⟩
  have hP2_xyz : PowerSeries.X ^ 2 ∣ ((diskSpec .P2).xPS - (diskSpec .P2).yPS - (diskSpec .P2).zPS) := by
    have hQ2 := (diskSpec .P2).qfPoly_PS
    have hx : (diskSpec .P2).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
    have hy : (diskSpec .P2).yPS = 1 + PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
    have hz0 : PowerSeries.coeff 0 (diskSpec .P2).zPS = 0 := (diskSpec .P2).coeff0_coords.2.2
    have h1 := congrArg (PowerSeries.coeff 1) hQ2; rw [hx, hy] at h1
    have hmul0 : ∀ a b : PowerSeries ℤ_[7], PowerSeries.coeff 0 (a * b) =
        PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := fun a b => by simp [PowerSeries.coeff_zero_eq_constantCoeff]
    have hmul1 : ∀ a b : PowerSeries ℤ_[7], PowerSeries.coeff 1 (a * b) =
        PowerSeries.coeff 0 a * PowerSeries.coeff 1 b + PowerSeries.coeff 1 a * PowerSeries.coeff 0 b := fun a b => by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i a * PowerSeries.coeff j b),
        Finset.sum_range_succ, Finset.sum_range_one]
    have hz1 : PowerSeries.coeff 1 (diskSpec .P2).zPS = -1 := by
      have hpow : ∀ a : PowerSeries ℤ_[7], a ^ 2 = a * a ∧ a ^ 3 = a * (a * a) ∧ a ^ 4 = (a * a) * (a * a) :=
        fun a => ⟨by ring, by ring, by ring⟩
      have h2c : ∀ a : PowerSeries ℤ_[7], PowerSeries.coeff 1 (2 * a) = 2 * PowerSeries.coeff 1 a := fun a => by
        rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
      have h3c : ∀ a : PowerSeries ℤ_[7], PowerSeries.coeff 1 (3 * a) = 3 * PowerSeries.coeff 1 a := fun a => by
        rw [← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul]
      simp only [qfPoly, (hpow (1 + PowerSeries.X)).1, (hpow (1 + PowerSeries.X)).2.1,
        (hpow (diskSpec .P2).zPS).1, (hpow (diskSpec .P2).zPS).2.1, (hpow (diskSpec .P2).zPS).2.2,
        one_pow, one_mul, map_add, map_sub, map_zero, h2c, h3c, hmul1, hmul0,
        PowerSeries.coeff_one, PowerSeries.coeff_X, hz0] at h1
      simp only [↓reduceIte, Nat.one_ne_zero, Nat.zero_ne_one, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one] at h1
      linear_combination h1
    refine hX2 _ (by rw [hx, hy, map_sub, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, hz0]; simp)
      (by rw [hx, hy, map_sub, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, hz1]; simp)
  have hP4_y2 : PowerSeries.X ^ 4 ∣ ((diskSpec .P4).yPS ^ 2 - (diskSpec .P4).xPS * (diskSpec .P4).zPS) := by
    have hQ4 := (diskSpec .P4).qfPoly_PS
    have hx : (diskSpec .P4).xPS = 1 := by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW]
    have hy : (diskSpec .P4).yPS = 1 + PowerSeries.X := by simp [diskSpec, DiskSpec.yPS, DiskSpec.coordsFromW]
    let u := (diskSpec .P4).yPS ^ 2 - (diskSpec .P4).xPS * (diskSpec .P4).zPS
    have hz_eq : (diskSpec .P4).zPS = (1 + PowerSeries.X) ^ 2 - u := by dsimp only [u]; rw [hx, hy]; ring
    let V := (1 + PowerSeries.X - 6 * PowerSeries.X ^ 2 - 14 * PowerSeries.X ^ 3 -
        20 * PowerSeries.X ^ 4 - 15 * PowerSeries.X ^ 5 - 4 * PowerSeries.X ^ 6) +
        u * (7 * PowerSeries.X + 13 * PowerSeries.X ^ 2 + 15 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4) -
        u ^ 2 * (2 + 5 * PowerSeries.X + 4 * PowerSeries.X ^ 2) + u ^ 3
    have hrel : u * V = -(PowerSeries.X ^ 4 * (2 + 7 * PowerSeries.X + 9 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4)) := by
      have hQ4' : qfPoly 1 (1 + PowerSeries.X) ((1 + PowerSeries.X) ^ 2 - u) = 0 := by rw [← hz_eq, ← hy, ← hx]; exact hQ4
      unfold qfPoly at hQ4'; dsimp only [V]; linear_combination hQ4'
    have hu0 : PowerSeries.constantCoeff u = 0 := by
      dsimp only [u]; rw [map_sub, map_pow, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
        (diskSpec .P4).coeff0_coords.1, (diskSpec .P4).coeff0_coords.2.1, (diskSpec .P4).coeff0_coords.2.2]
      simp only [diskSpec]; ring
    have hV0 : PadicInt.toZMod (PowerSeries.constantCoeff V) ≠ 0 := by
      have hc : PowerSeries.constantCoeff V = 1 := by
        simp only [V, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.constantCoeff_X, hu0]; ring
      rw [hc, map_one]; decide
    refine ⟨-(2 + 7 * PowerSeries.X + 9 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) * invUnitPS V hV0, ?_⟩
    calc u = u * (V * invUnitPS V hV0) := by rw [mul_invUnitPS, mul_one]
      _ = (u * V) * invUnitPS V hV0 := by ring
      _ = _ := by rw [hrel]; ring
  exact ⟨hP0_z, hP0_l0, hP0_y2, hP1_z, dvd_sub hP1_x (dvd_mul_of_dvd_right hP1_z 3), dvd_sub hP1_x hP1_z,
    hP2_z, dvd_add hP2_xy hP2_z, hP2_xyz,
    hX1 _ (by rw [map_sub, (diskSpec .P3).coeff0_coords.1, (diskSpec .P3).coeff0_coords.2.2]; simp [diskSpec]),
    hX1 _ (by rw [map_sub, map_sub, (diskSpec .P3).coeff0_coords.1, (diskSpec .P3).coeff0_coords.2.1, (diskSpec .P3).coeff0_coords.2.2]; simp [diskSpec]),
    hX1 _ (by rw [map_sub, map_add, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, (diskSpec .P4).coeff0_coords.1,
      (diskSpec .P4).coeff0_coords.2.1, (diskSpec .P4).coeff0_coords.2.2]; simp [diskSpec]; ring),
    hX1 _ (by rw [map_sub, (diskSpec .P4).coeff0_coords.1, (diskSpec .P4).coeff0_coords.2.2]; simp [diskSpec]),
    hP4_y2,
    hX1 _ (by rw [map_sub, (diskSpec .P5).coeff0_coords.1, (diskSpec .P5).coeff0_coords.2.2]; simp [diskSpec]),
    hX1 _ (by rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_pow, map_mul,
                ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P5).coeff0_coords.1,
                (diskSpec .P5).coeff0_coords.2.1, (diskSpec .P5).coeff0_coords.2.2]
              simp only [diskSpec]; ring)⟩

/-- Exact vanishing of `wAltPSNum` and `wAltPSDen` below `wAltOrd Q B` and unitness at `wAltOrd Q B`
for ALL 70 pairs `(Q ∈ {P0..P6}, B ≠ Q)`. -/
theorem wAlt_order_spec (Q : Disk11) (hQ : IsRatDisk Q) (B : Disk11) (hBQ : B ≠ Q) :
    (∀ j < wAltOrd Q B, PowerSeries.coeff j (wAltPSNum Q B) = 0) ∧
    (∀ j < wAltOrd Q B, PowerSeries.coeff j (wAltPSDen Q B) = 0) ∧
    PadicInt.toZMod (PowerSeries.coeff (wAltOrd Q B) (wAltPSNum Q B)) ≠ 0 ∧
    PadicInt.toZMod (PowerSeries.coeff (wAltOrd Q B) (wAltPSDen Q B)) ≠ 0 := by
  have hu : PadicInt.toZMod (PowerSeries.coeff (wAltOrd Q B) (wAltPSNum Q B)) ≠ 0 ∧
      PadicInt.toZMod (PowerSeries.coeff (wAltOrd Q B) (wAltPSDen Q B)) ≠ 0 := by
    have hlt : wAltOrd Q B < 9 := lt_of_le_of_lt (wAltOrd_le_four Q B) (by omega)
    rw [← toZMod_comp_toZModPow 5 (by omega), ← toZMod_comp_toZModPow 5 (by omega)]
    have hN : PadicInt.toZModPow 5 (PowerSeries.coeff (wAltOrd Q B) (wAltPSNum Q B)) =
        ((wAlt9LNum Q B).getD (wAltOrd Q B) 0 : ZMod (7 ^ 5)) :=
      congrArg (fun s : ModSerN 9 => s.coeff ⟨wAltOrd Q B, hlt⟩) (toModSerN9_wAlt Q B).1
    have hD : PadicInt.toZModPow 5 (PowerSeries.coeff (wAltOrd Q B) (wAltPSDen Q B)) =
        ((wAlt9LDen Q B).getD (wAltOrd Q B) 0 : ZMod (7 ^ 5)) :=
      congrArg (fun s : ModSerN 9 => s.coeff ⟨wAltOrd Q B, hlt⟩) (toModSerN9_wAlt Q B).2
    rw [hN, hD]
    have hcheck : ∀ n : ℕ, Nat.mod n 7 ≠ 0 →
        ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (n : ZMod (7 ^ 5)) ≠ 0 := fun n hn h0 => by
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0; exact hn (Nat.mod_eq_zero_of_dvd h0)
    refine ⟨hcheck _ ?_, hcheck _ ?_⟩
    · rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases B <;> first | exact absurd rfl hBQ | decide +kernel
    · rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases B <;> first | exact absurd rfl hBQ | decide +kernel
  have hvan_all : (∀ j < wAltOrd Q B, PowerSeries.coeff j (wAltPSNum Q B) = 0) ∧
      (∀ j < wAltOrd Q B, PowerSeries.coeff j (wAltPSDen Q B) = 0) := by
    have hdvd : ∀ {k : ℕ} {f : PowerSeries ℤ_[7]}, (PowerSeries.X ^ k ∣ f) →
        ∀ j < k, PowerSeries.coeff j f = 0 := fun {k} _ ⟨g, hg⟩ j hj => by
      rw [hg, PowerSeries.coeff_X_pow_mul']; simp [show ¬ (k ≤ j) by omega]
    have hmul : ∀ {a b : ℕ} {f g : PowerSeries ℤ_[7]},
        PowerSeries.X ^ a ∣ f → PowerSeries.X ^ b ∣ g → PowerSeries.X ^ (a + b) ∣ f * g :=
      fun ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u * v, by rw [hu, hv, pow_add]; ring⟩
    have hpow : ∀ {a k : ℕ} {f : PowerSeries ℤ_[7]},
        PowerSeries.X ^ a ∣ f → PowerSeries.X ^ (a * k) ∣ f ^ k :=
      fun {a} {k} _ h => by simpa [pow_mul] using pow_dvd_pow_of_dvd h k
    rcases wAlt_van_facts with
      ⟨hP0_z, hP0_l0, hP0_y2, hP1_z, hP1_m1, hP1_xz, hP2_z, hP2_m2, hP2_xyz, hP3_xz, hP3_xyz,
       hP4_m4, hP4_xz, hP4_y2, hP5_xz, hP5_y2⟩
    rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun _ hj => by simp [wAltOrd] at hj, fun _ hj => by simp [wAltOrd] at hj⟩
    · exact ⟨fun _ hj => by simp [wAltOrd] at hj, fun _ hj => by simp [wAltOrd] at hj⟩
    · exact ⟨fun _ hj => by simp [wAltOrd] at hj, fun _ hj => by simp [wAltOrd] at hj⟩
    · cases B with
      | P0 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_left (hmul (dvd_mul_of_dvd_right hP0_z _) hP0_l0) _),
                hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hP0_y2 _) _) _)⟩
      | P1 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hmul hP1_xz hP1_z) _) _),
                hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hpow (k := 2) hP1_m1) _) _)⟩
      | P2 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hP2_z _) _) _),
                hdvd (dvd_mul_of_dvd_right hP2_m2 _)⟩
      | P3 => exact absurd rfl hBQ
      | P4 =>
        unfold wAltOrd wAltPSNum wAltPSDen; dsimp only
        refine ⟨hdvd (by
                  rcases hmul hP4_xz (hpow (k := 3) hP4_m4) with ⟨g, hg⟩
                  refine ⟨g * (diskSpec .P4).zPS * ((diskSpec .P4).yPS + 3 * (diskSpec .P4).zPS), ?_⟩
                  linear_combination (diskSpec .P4).zPS * ((diskSpec .P4).yPS + 3 * (diskSpec .P4).zPS) * hg),
                hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hP4_y2 _) _) _)⟩
      | P5 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hP5_xz _) _) _),
                hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hP5_y2 _) _) _)⟩
      | P6 | V0 | V1 | V2 | V3 => exact ⟨fun _ hj => by simp [wAltOrd] at hj, fun _ hj => by simp [wAltOrd] at hj⟩
    · exact ⟨fun _ hj => by simp [wAltOrd] at hj, fun _ hj => by simp [wAltOrd] at hj⟩
    · cases B with
      | P0 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hmul hP0_y2 hP0_l0) _) _),
                hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hpow (k := 2) hP0_z) _) _)⟩
      | P1 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hpow (k := 2) hP1_m1) _) _),
                hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hpow (k := 2) hP1_z) _) _)⟩
      | P2 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_right (hpow (k := 2) hP2_m2) _),
                hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hpow (k := 2) hP2_z) _) _)⟩
      | P4 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hP4_y2 _) _) _),
                hdvd (dvd_mul_of_dvd_right (hpow (k := 4) hP4_m4) _)⟩
      | P5 => exact absurd rfl hBQ
      | P3 | P6 | V0 | V1 | V2 | V3 => exact ⟨fun _ hj => by simp [wAltOrd] at hj, fun _ hj => by simp [wAltOrd] at hj⟩
    · cases B with
      | P0 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_left (hmul (dvd_mul_of_dvd_right hP0_y2 _) hP0_l0) _),
                hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hpow (k := 2) hP0_z) _) _) _)⟩
      | P1 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_right (hpow (k := 3) hP1_m1) _),
                hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hmul (hpow (k := 2) hP1_z) hP1_xz) _) _)⟩
      | P2 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hP2_xyz _) _) _),
                hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hpow (k := 2) hP2_z) _) _) _)⟩
      | P3 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hP3_xyz _) _) _),
                hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hP3_xz _) _) _)⟩
      | P4 =>
        unfold wAltOrd wAltPSNum wAltPSDen; dsimp only
        refine ⟨hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hP4_y2 _) _) _),
                hdvd (by
                  rcases hmul hP4_xz (hpow (k := 3) hP4_m4) with ⟨g, hg⟩
                  refine ⟨g * (diskSpec .P4).zPS ^ 2 * ((diskSpec .P4).xPS + (diskSpec .P4).yPS + (diskSpec .P4).zPS), ?_⟩
                  linear_combination (diskSpec .P4).zPS ^ 2 * ((diskSpec .P4).xPS + (diskSpec .P4).yPS + (diskSpec .P4).zPS) * hg)⟩
      | P5 =>
        dsimp only [wAltOrd, wAltPSNum, wAltPSDen]
        refine ⟨hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hP5_y2 _) _) _),
                hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hP5_xz _) _) _)⟩
      | P6 => exact absurd rfl hBQ
      | V0 | V1 | V2 | V3 => exact ⟨fun _ hj => by simp [wAltOrd] at hj, fun _ hj => by simp [wAltOrd] at hj⟩
  exact ⟨hvan_all.1, hvan_all.2, hu.1, hu.2⟩

/-- Computable mod-`7^5` tiny pairing `h7LocQ7 (tinyDiv [(B, m, 0)]) (baseAltQ7 Q)` for rational `Q ∈ {P0..P6}`, `B ≠ Q`. -/
def h7TinyBaseAltRat5 (Q B : Disk11) (m : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  (∑ k : Fin 3, (aRatInt Q k : ZMod (7 ^ 5)) * h7TinyW5 k B m) +
  intModSerN4 (dlogModSerN4_of_N9 (wAltOrd Q B) (wAltOrd_le_four Q B) (ofList9 (wAlt9LNum Q B)) (ofList9 (wAlt9LDen Q B))) m

/-- Computable mod-`7^5` base-base pairing `h7LocQ7 (baseDiv0Q7 B) (baseAltQ7 Q)` for rational `Q ≠ P0`, `B ≠ Q`. -/
def h7BaseDiv0BaseAltRat5 (Q B : Disk11) : ZMod (7 ^ 5) :=
  if B = .P0 then 0 else
  let cNB : ZMod (7 ^ 5) := ((wAlt9LNum Q B).getD (wAltOrd Q B) 0 : ZMod (7 ^ 5))
  let cDB : ZMod (7 ^ 5) := ((wAlt9LDen Q B).getD (wAltOrd Q B) 0 : ZMod (7 ^ 5))
  let cN0 : ZMod (7 ^ 5) := ((wAlt9LNum Q .P0).getD (wAltOrd Q .P0) 0 : ZMod (7 ^ 5))
  let cD0 : ZMod (7 ^ 5) := ((wAlt9LDen Q .P0).getD (wAltOrd Q .P0) 0 : ZMod (7 ^ 5))
  (∑ k : Fin 3, (aRatInt Q k : ZMod (7 ^ 5)) * baseHeightW5 B k) +
  log7Mod5 (cNB * cDB⁻¹) - log7Mod5 (cN0 * cD0⁻¹)

lemma support_zsmul_subset {α : Type*} (k : ℤ) (f : α →₀ ℤ) :
    (k • f).support ⊆ f.support := fun x hx =>
  Finsupp.mem_support_iff.mpr fun h0 => Finsupp.mem_support_iff.mp hx (by simp [h0])

lemma h7LocQ7_sub_right {D E₁ E₂ : Stage2.Div0 ℚ_[7]}
    (h1 : Disjoint D.1.support E₁.1.support) (h2 : Disjoint D.1.support E₂.1.support) :
    h7LocQ7 D (E₁ - E₂) = h7LocQ7 D E₁ - h7LocQ7 D E₂ := by
  rw [h7LocQ7_symm, h7LocQ7_sub_left h1.symm h2.symm, h7LocQ7_symm E₁ D, h7LocQ7_symm E₂ D]

lemma h7LocQ7_zsmul_left (n : ℤ) {D E : Stage2.Div0 ℚ_[7]} (hDE : Disjoint D.1.support E.1.support) :
    h7LocQ7 (n • D) E = (n : ℤ_[7]) * h7LocQ7 D E := by
  have hnat : ∀ k : ℕ, h7LocQ7 ((k : ℤ) • D) E = (k : ℤ_[7]) * h7LocQ7 D E := fun k => by
    induction k with
    | zero => simp [h7LocQ7_zero_left]
    | succ m ih =>
      rw [Nat.cast_succ, add_zsmul, one_zsmul, h7LocQ7_add_left (Disjoint.mono_left (support_zsmul_subset _ _) hDE) hDE,
        ih, Nat.cast_succ]; ring
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using hnat k
  · rw [neg_zsmul, h7LocQ7_neg_left (Disjoint.mono_left (support_zsmul_subset _ _) hDE), hnat k]; push_cast; ring

lemma h7LocQ7_zsmul_right (n : ℤ) {D E : Stage2.Div0 ℚ_[7]} (hDE : Disjoint D.1.support E.1.support) :
    h7LocQ7 D (n • E) = (n : ℤ_[7]) * h7LocQ7 D E := by
  rw [h7LocQ7_symm, h7LocQ7_zsmul_left n hDE.symm, h7LocQ7_symm E D]

lemma toZModPow5_log7_div_Z7 (a b : ℤ_[7])
    (ha : PadicInt.toZMod a ≠ 0) (hb : PadicInt.toZMod b ≠ 0) :
    PadicInt.toZModPow 5 (log7 ((a : ℚ_[7]) / (b : ℚ_[7]))) =
      log7Mod5 (PadicInt.toZModPow 5 a * (PadicInt.toZModPow 5 b)⁻¹) := by
  let u : ℤ_[7] := a * invOfToZModNeZero b hb
  have hu : PadicInt.toZMod u ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero ha (fun h0 => by
      have hm := congrArg PadicInt.toZMod (invOfToZModNeZero_mul b hb)
      rw [map_mul, h0, zero_mul, map_one] at hm; exact zero_ne_one hm)
  have hcoe : (u : ℚ_[7]) = (a : ℚ_[7]) / (b : ℚ_[7]) := by
    have hb_ne : (b : ℚ_[7]) ≠ 0 := fun h0 => hb (by rw [PadicInt.coe_eq_zero.mp h0, map_zero])
    have hm : (invOfToZModNeZero b hb : ℚ_[7]) * (b : ℚ_[7]) = 1 := by
      have := congrArg ((↑) : ℤ_[7] → ℚ_[7]) (invOfToZModNeZero_mul b hb)
      simpa [PadicInt.coe_mul] using this
    rw [PadicInt.coe_mul, eq_div_iff hb_ne, mul_assoc, mul_comm (invOfToZModNeZero b hb : ℚ_[7]) (b : ℚ_[7]),
      mul_comm (b : ℚ_[7]) (invOfToZModNeZero b hb : ℚ_[7]), hm, mul_one]
  have hinv5 : PadicInt.toZModPow 5 (invOfToZModNeZero b hb) = (PadicInt.toZModPow 5 b)⁻¹ := by
    have hmul : PadicInt.toZModPow 5 (invOfToZModNeZero b hb) * PadicInt.toZModPow 5 b = 1 := by
      rw [← map_mul, invOfToZModNeZero_mul, map_one]
    have hb5 : mod5To7 (PadicInt.toZModPow 5 b) ≠ 0 := by
      change ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (PadicInt.toZModPow 5 b) ≠ 0
      rwa [toZMod_comp_toZModPow 5 (by omega)]
    have hbi := zmod5_mul_inv_of_mod7 hb5
    calc PadicInt.toZModPow 5 (invOfToZModNeZero b hb)
        = PadicInt.toZModPow 5 (invOfToZModNeZero b hb) * (PadicInt.toZModPow 5 b * (PadicInt.toZModPow 5 b)⁻¹) := by
          rw [hbi, mul_one]
      _ = (PadicInt.toZModPow 5 (invOfToZModNeZero b hb) * PadicInt.toZModPow 5 b) * (PadicInt.toZModPow 5 b)⁻¹ := by ring
      _ = (PadicInt.toZModPow 5 b)⁻¹ := by rw [hmul, one_mul]
  rw [← hcoe, toZModPow5_log7_unit hu, map_mul, hinv5]

lemma ptPlace_notMem_RLineQ7 (B : Disk11) (m : ℤ_[7]) (l : Fin 4) :
    Stage2.ptPlace (diskParamPt B m) ∉ (RLineF ℚ_[7] l).support := fun hmem => by
  have h0 := redDiv7_RLineQ7_disk_eq_zero l B
  have hpos : 0 < RLineF ℚ_[7] l (Stage2.ptPlace (diskParamPt B m)) :=
    lt_of_le_of_ne (RLineF_nonneg l _) (Ne.symm (Finsupp.mem_support_iff.mp hmem))
  have hle : Finsupp.single (Stage2.ptPlace (diskParamPt B m)) (1 : ℤ) ≤ RLineF ℚ_[7] l := fun v => by
    by_cases hv : v = Stage2.ptPlace (diskParamPt B m)
    · subst hv; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hv]; exact RLineF_nonneg l v
  have hred := redDiv7_nonneg (sub_nonneg.mpr hle) (Stage2.ptPlace (diskPt7 B))
  rw [map_sub, Finsupp.sub_apply, h0, redDiv7_ptPlace, redPt7_diskParamPt, Finsupp.single_eq_same] at hred
  simp at hred

lemma ptPlace_notMem_D0_altQ7 (B : Disk11) (m : ℤ_[7]) :
    Stage2.ptPlace (diskParamPt B m) ∉ D0_altQ7.support := fun hmem => by
  have hR0 := ptPlace_notMem_RLineQ7 B m 0
  have hL1 : Stage2.ptPlace (diskParamPt B m) ∉ (Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne).support := by
    rw [Finsupp.mem_support_iff, not_not]
    have hne : Stage2.evalV 1 (L1_V1_b ℚ_[7]) ((diskParam B m).1 : ℚ_[7]) ((diskParam B m).2.1 : ℚ_[7]) ((diskParam B m).2.2 : ℚ_[7]) ≠ 0 := by
      rw [L1_V1_b, Stage2.evalV_linFormV1 _ _ _ _ _ _ (diskParam_coe_qfPoly B m)]
      intro h0
      have hz : (diskParam B m).1 + (diskParam B m).2.1 + (diskParam B m).2.2 = 0 := by
        apply PadicInt.coe_eq_zero.mp; push_cast; linear_combination h0
      have hm := congrArg PadicInt.toZMod hz
      rcases (diskSpec B).paramAt_toZMod (7 * m) (dvd_mul_right 7 m) with ⟨hpx, hpy, hpz⟩
      rcases toZMod_diskSpec_coords B with ⟨hx, hy, hz'⟩
      simp only [diskParam, map_add, map_zero] at hm
      rw [show (diskSpec B).param m = (diskSpec B).paramAt (7 * m) (dvd_mul_right 7 m) from rfl,
        hpx, hpy, hpz, hx, hy, hz'] at hm
      cases B <;> exact (by decide : _ ≠ (0 : ZMod 7)) hm
    have hnot := (Stage2.divHom_ptPlace_pos_iff 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne _ _ _
      (diskParam_coe_ne B m) (diskParam_coe_qfPoly B m)).not.mpr hne
    exact le_antisymm (not_lt.mp hnot) (Stage2.divHom_nonneg 1 _ _ _)
  rcases Finset.mem_union.mp (Finsupp.support_sub hmem) with h1 | h2
  · exact hL1 h1
  · exact hR0 h2

lemma disjoint_tinyDiv1_baseAltQ7 (B Q : Disk11) (hBQ : B ≠ Q) (m1 m0 : ℤ_[7]) :
    Disjoint (tinyDiv [(B, m1, m0)]).support (baseAltQ7 Q).1.support := by
  rw [Finset.disjoint_left]; intro v hv1 hv2
  simp only [tinyDiv, add_zero] at hv1
  have hsub : v = Stage2.ptPlace (diskParamPt B m1) ∨ v = Stage2.ptPlace (diskParamPt B m0) := by
    rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with ha | hb
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset ha))
    · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hb))
  rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with hq | hd
  · have hvQ := Finset.mem_singleton.mp (Finsupp.support_single_subset hq)
    rcases hsub with rfl | rfl <;> exact hBQ (ptPlace_diskParamPt_inj hvQ).1
  · rcases hsub with rfl | rfl <;> exact ptPlace_notMem_D0_altQ7 B _ hd

lemma disjoint_baseDiv0Q7_baseAltQ7 (B Q : Disk11) (hBQ : B ≠ Q) (hQ0 : Q ≠ .P0) :
    Disjoint (baseDiv0Q7 B).1.support (baseAltQ7 Q).1.support := by
  have hP0 : Stage2.Place.inf .P0 = Stage2.ptPlace (diskParamPt .P0 0) := (ptPlace_diskParamPt_inf .P0).symm
  rw [Finset.disjoint_left]; intro v hv1 hv2
  have hsub : v = Stage2.ptPlace (diskParamPt B 0) ∨ v = Stage2.ptPlace (diskParamPt .P0 0) := by
    rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with ha | hb
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset ha))
    · rw [← hP0]; exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hb))
  rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with hq | hd
  · have hvQ := Finset.mem_singleton.mp (Finsupp.support_single_subset hq)
    rcases hsub with rfl | rfl
    · exact hBQ (ptPlace_diskParamPt_inj hvQ).1
    · exact hQ0 (ptPlace_diskParamPt_inj hvQ).1.symm
  · rcases hsub with rfl | rfl <;> exact ptPlace_notMem_D0_altQ7 _ 0 hd

lemma disjoint_tinyDiv1_baseOffsetQ7 (B : Disk11) (m1 m0 : ℤ_[7]) :
    Disjoint (tinyDiv [(B, m1, m0)]).support baseOffsetQ7.1.support := by
  rw [Finset.disjoint_left]; intro v hv1 hv2
  simp only [tinyDiv, add_zero] at hv1
  have hsub : v = Stage2.ptPlace (diskParamPt B m1) ∨ v = Stage2.ptPlace (diskParamPt B m0) := by
    rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with ha | hb
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset ha))
    · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hb))
  rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with hd | hr
  · rcases hsub with rfl | rfl <;> exact ptPlace_notMem_D0_altQ7 B _ (support_zsmul_subset _ _ hd)
  · rcases hsub with rfl | rfl <;> exact ptPlace_notMem_RLineQ7 B _ 0 hr

lemma disjoint_baseDiv0Q7_baseOffsetQ7 (B : Disk11) :
    Disjoint (baseDiv0Q7 B).1.support baseOffsetQ7.1.support := by
  have hP0 : Stage2.Place.inf .P0 = Stage2.ptPlace (diskParamPt .P0 0) := (ptPlace_diskParamPt_inf .P0).symm
  rw [Finset.disjoint_left]; intro v hv1 hv2
  have hsub : v = Stage2.ptPlace (diskParamPt B 0) ∨ v = Stage2.ptPlace (diskParamPt .P0 0) := by
    rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with ha | hb
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset ha))
    · rw [← hP0]; exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hb))
  rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with hd | hr
  · rcases hsub with rfl | rfl <;> exact ptPlace_notMem_D0_altQ7 _ 0 (support_zsmul_subset _ _ hd)
  · rcases hsub with rfl | rfl <;> exact ptPlace_notMem_RLineQ7 _ 0 0 hr

private lemma disjoint_tinyDiv1_WBasisQ7_b (B : Disk11) (m1 m0 : ℤ_[7]) (k : Fin 3) :
    Disjoint (tinyDiv [(B, m1, m0)]).support (WBasisQ7 k).1.support := by
  rw [Finset.disjoint_left]; intro v hv1 hv2
  simp only [tinyDiv, add_zero] at hv1
  have hsub : v = Stage2.ptPlace (diskParamPt B m1) ∨ v = Stage2.ptPlace (diskParamPt B m0) := by
    rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with ha | hb
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset ha))
    · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hb))
  rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with h0 | hk
  · rcases hsub with rfl | rfl <;> exact ptPlace_notMem_RLineQ7 B _ 0 h0
  · rcases hsub with rfl | rfl <;> exact ptPlace_notMem_RLineQ7 B _ k.succ hk

/-- **Exact Rational Tiny–`baseAltQ7` Readout (BOTH `intPS` formula AND mod `7^5`)** for ALL 70 pairs `(Q ∈ {P0..P6}, B ≠ Q)`. -/
theorem h7LocQ7_tiny_baseAlt_rat (Q : Disk11) (hQ : IsRatDisk Q) (B : Disk11) (hBQ : B ≠ Q) (m1 m0 : ℤ_[7]) :
    let hspec := wAlt_order_spec Q hQ B hBQ
    let qN := divXPowPS (wAltOrd Q B) (wAltPSNum Q B) hspec.1
    let qD := divXPowPS (wAltOrd Q B) (wAltPSDen Q B) hspec.2.1
    have hqN : PadicInt.toZMod (PowerSeries.constantCoeff qN) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hspec.2.2.1
    have hqD : PadicInt.toZMod (PowerSeries.constantCoeff qD) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hspec.2.2.2
    let dlog := derivPS qN * invUnitPS qN hqN - derivPS qD * invUnitPS qD hqD
    h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ (baseAltQ7 Q) =
      (∑ k : Fin 3, (aRatInt Q k : ℤ_[7]) *
        ((intPS (nuWBasisPS k B) m1 - intPS (nuWBasisPS k B) m0) +
         ∑ i : Fin 3, alphaBasis k i * (intPS ((diskSpec B).omegaPullPS i) m1 - intPS ((diskSpec B).omegaPullPS i) m0))) +
      (intPS dlog m1 - intPS dlog m0) ∧
    PadicInt.toZModPow 5 (h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ (baseAltQ7 Q)) =
      h7TinyBaseAltRat5 Q B (PadicInt.toZModPow 5 m1) - h7TinyBaseAltRat5 Q B (PadicInt.toZModPow 5 m0) := by
  intro hspec qN qD hqN hqD dlog
  have hdiv := h7LocQ7_divFunc_tinyDiv1_of_divXPowPS B (wAltQ7 Q) (wAltOrd Q B)
    (wAltPSNum Q B) (wAltPSDen Q B) hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2 (ptLaurentEmb_wAltQ7 Q hQ B) m1 m0
  have hdW := disjoint_tinyDiv1_WBasisQ7_b B m1 m0
  have hdSum : Disjoint (tinyDiv [(B, m1, m0)]).support (∑ k : Fin 3, aRatInt Q k • WBasisQ7 k).1.support := by
    rw [Fin.sum_univ_three]
    exact Disjoint.mono_right (Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_add Finset.Subset.rfl))
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨Disjoint.mono_right (support_zsmul_subset _ _) (hdW 0), Disjoint.mono_right (support_zsmul_subset _ _) (hdW 1)⟩,
        Disjoint.mono_right (support_zsmul_subset _ _) (hdW 2)⟩)
  have hdecomp : h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ (baseAltQ7 Q) =
      (∑ k : Fin 3, (aRatInt Q k : ℤ_[7]) * h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ (WBasisQ7 k)) +
      h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ (Stage2.divFunc (wAltQ7 Q)) := by
    rw [baseAltQ7_rat_decomp Q hQ, h7LocQ7_add_right hdSum hdiv.1.symm]
    congr 1; rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hd01 : Disjoint (tinyDiv [(B, m1, m0)]).support (aRatInt Q 0 • WBasisQ7 0 + aRatInt Q 1 • WBasisQ7 1).1.support :=
      Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr
        ⟨Disjoint.mono_right (support_zsmul_subset _ _) (hdW 0), Disjoint.mono_right (support_zsmul_subset _ _) (hdW 1)⟩)
    rw [h7LocQ7_add_right hd01 (Disjoint.mono_right (support_zsmul_subset _ _) (hdW 2)),
      h7LocQ7_add_right (Disjoint.mono_right (support_zsmul_subset _ _) (hdW 0)) (Disjoint.mono_right (support_zsmul_subset _ _) (hdW 1)),
      h7LocQ7_zsmul_right _ (hdW 0), h7LocQ7_zsmul_right _ (hdW 1), h7LocQ7_zsmul_right _ (hdW 2)]
  have hsplit_tiny : (⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) =
      ⟨tinyDiv [(B, m1, 0)], degDiv_tinyDiv _⟩ - ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ := by
    apply Subtype.ext; change tinyDiv [(B, m1, m0)] = tinyDiv [(B, m1, 0)] - tinyDiv [(B, m0, 0)]
    simp only [tinyDiv, add_zero]; abel
  have hW_sub : ∀ k : Fin 3, h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ (WBasisQ7 k) =
      h7LocQ7 ⟨tinyDiv [(B, m1, 0)], degDiv_tinyDiv _⟩ (WBasisQ7 k) -
      h7LocQ7 ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ (WBasisQ7 k) := fun k => by
    rw [hsplit_tiny, h7LocQ7_sub_left (disjoint_tinyDiv1_WBasisQ7_b B m1 0 k) (disjoint_tinyDiv1_WBasisQ7_b B m0 0 k)]
  have hdiv2 : h7LocQ7 (Stage2.divFunc (wAltQ7 Q)) ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ =
      intPS dlog m1 - intPS dlog m0 := hdiv.2
  refine ⟨?_, ?_⟩
  · rw [hdecomp, h7LocQ7_symm _ (Stage2.divFunc (wAltQ7 Q)), hdiv2]
    refine congrArg (· + (intPS dlog m1 - intPS dlog m0)) (Finset.sum_congr rfl fun k _ => ?_)
    rw [hW_sub k, h7LocQ7_tiny_WBasis_all k B m1, h7LocQ7_tiny_WBasis_all k B m0]
    congr 1; simp only [intOmega, Fin.sum_univ_three]; ring
  · have hdlog4 : toModSerN 4 dlog =
        dlogModSerN4_of_N9 (wAltOrd Q B) (wAltOrd_le_four Q B) (ofList9 (wAlt9LNum Q B)) (ofList9 (wAlt9LDen Q B)) := by
      have h1 := toModSerN4_dlog_divXPowPS (wAltOrd Q B) (wAltOrd_le_four Q B) (wAltPSNum Q B) (wAltPSDen Q B)
        hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2
      rw [(toModSerN9_wAlt Q B).1, (toModSerN9_wAlt Q B).2] at h1
      exact h1
    rw [hdecomp, h7LocQ7_symm _ (Stage2.divFunc (wAltQ7 Q)), hdiv2, map_add, map_sum, map_sub,
      toZModPow5_intPS_eq_intModSerN4, toZModPow5_intPS_eq_intModSerN4, hdlog4]
    dsimp only [h7TinyBaseAltRat5]
    generalize dlogModSerN4_of_N9 (wAltOrd Q B) (wAltOrd_le_four Q B) (ofList9 (wAlt9LNum Q B)) (ofList9 (wAlt9LDen Q B)) = D
    simp only [hW_sub, map_mul, map_intCast, map_sub, toZModPow5_h7LocQ7_tiny_WBasis, Fin.sum_univ_three]
    ring

/-- Exact `QcSeries` (with `c 0 = 0`) for `m ↦ h7LocQ7 (tinyDiv [(B, m0 + m * sTilde(7m), m0)]) (baseAltQ7 Q)` (`Q` rational, `B ≠ Q`). -/
noncomputable def qcSeries_tiny_baseAlt_rat (Q : Disk11) (hQ : IsRatDisk Q) (B : Disk11) (hBQ : B ≠ Q)
    (m0 : ℤ_[7]) (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    let sTilde := divXPowPS 1 s (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rwa [PowerSeries.coeff_zero_eq_constantCoeff])
    QcSeries (fun m => h7LocQ7 ⟨tinyDiv [(B, m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde, m0)], degDiv_tinyDiv _⟩ (baseAltQ7 Q)) :=
  let hspec := wAlt_order_spec Q hQ B hBQ
  let qN := divXPowPS (wAltOrd Q B) (wAltPSNum Q B) hspec.1
  let qD := divXPowPS (wAltOrd Q B) (wAltPSDen Q B) hspec.2.1
  have hqN : PadicInt.toZMod (PowerSeries.constantCoeff qN) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hspec.2.2.1
  have hqD : PadicInt.toZMod (PowerSeries.constantCoeff qD) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add]; exact hspec.2.2.2
  let dlog := derivPS qN * invUnitPS qN hqN - derivPS qD * invUnitPS qD hqD
  let S_W : QcSeries _ := QcSeries.fin3Sum _ fun k =>
    ((QcSeries.ofIntPSShiftedComp (nuWBasisPS k B) m0 s hs).add
      (QcSeries.fin3Sum _ fun i =>
        (QcSeries.ofIntPSShiftedComp ((diskSpec B).omegaPullPS i) m0 s hs).smulZ7 (alphaBasis k i))).zsmul (aRatInt Q k)
  (S_W.add (QcSeries.ofIntPSShiftedComp dlog m0 s hs)).cast (by
    funext m; exact (h7LocQ7_tiny_baseAlt_rat Q hQ B hBQ _ m0).1.symm)

theorem qcSeries_tiny_baseAlt_rat_c0 (Q : Disk11) (hQ : IsRatDisk Q) (B : Disk11) (hBQ : B ≠ Q)
    (m0 : ℤ_[7]) (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    (qcSeries_tiny_baseAlt_rat Q hQ B hBQ m0 s hs).c 0 = 0 := by
  simp only [qcSeries_tiny_baseAlt_rat, QcSeries.cast, QcSeries.add, QcSeries.fin3Sum, QcSeries.zsmul,
    QcSeries.smulZ7, QcSeries.ofIntPSShiftedComp_c0, mul_zero, add_zero]

/-- Exact mod-`7^5` base–base readout `h7LocQ7 (baseDiv0Q7 B) (baseAltQ7 Q)` for ALL 60 pairs (`Q ∈ {P1..P6}`, `B ≠ Q`). -/
theorem toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat (Q : Disk11) (hQ : IsRatDisk Q) (hQ0 : Q ≠ .P0)
    (B : Disk11) (hBQ : B ≠ Q) :
    PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 B) (baseAltQ7 Q)) = h7BaseDiv0BaseAltRat5 Q B := by
  by_cases hB0 : B = .P0
  · subst hB0
    have hP0 : Stage2.ptPlace (diskParamPt .P0 0) = Stage2.Place.inf .P0 := ptPlace_diskParamPt_inf .P0
    have hz : baseDiv0Q7 .P0 = 0 := Subtype.ext (by
      change Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1 = 0
      rw [hP0, sub_self])
    rw [hz, h7LocQ7_zero_left, map_zero]; simp [h7BaseDiv0BaseAltRat5]
  · have hspecB := wAlt_order_spec Q hQ B hBQ
    have hspec0 := wAlt_order_spec Q hQ .P0 (Ne.symm hQ0)
    have hdiv := h7LocQ7_divFunc_baseDiv0Q7_of_divXPowPS B (wAltQ7 Q)
      (wAltOrd Q B) (wAltOrd Q .P0) (wAltPSNum Q B) (wAltPSDen Q B) (wAltPSNum Q .P0) (wAltPSDen Q .P0)
      hspecB.1 hspecB.2.1 hspecB.2.2.1 hspecB.2.2.2 hspec0.1 hspec0.2.1 hspec0.2.2.1 hspec0.2.2.2
      (ptLaurentEmb_wAltQ7 Q hQ B 0) (ptLaurentEmb_wAltQ7 Q hQ .P0 0)
    have hdW := disjoint_baseDiv0Q7_WBasisQ7 B
    have hdSum : Disjoint (baseDiv0Q7 B).1.support (∑ k : Fin 3, aRatInt Q k • WBasisQ7 k).1.support := by
      rw [Fin.sum_univ_three]
      exact Disjoint.mono_right (Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_add Finset.Subset.rfl))
        (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨Disjoint.mono_right (support_zsmul_subset _ _) (hdW 0), Disjoint.mono_right (support_zsmul_subset _ _) (hdW 1)⟩,
          Disjoint.mono_right (support_zsmul_subset _ _) (hdW 2)⟩)
    rw [baseAltQ7_rat_decomp Q hQ, h7LocQ7_add_right hdSum hdiv.1.symm, h7LocQ7_symm _ (Stage2.divFunc (wAltQ7 Q)), hdiv.2]
    have hW_sum : h7LocQ7 (baseDiv0Q7 B) (∑ k : Fin 3, aRatInt Q k • WBasisQ7 k) =
        ∑ k : Fin 3, (aRatInt Q k : ℤ_[7]) * h7LocQ7 (baseDiv0Q7 B) (WBasisQ7 k) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have hd01 : Disjoint (baseDiv0Q7 B).1.support (aRatInt Q 0 • WBasisQ7 0 + aRatInt Q 1 • WBasisQ7 1).1.support :=
        Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr
          ⟨Disjoint.mono_right (support_zsmul_subset _ _) (hdW 0), Disjoint.mono_right (support_zsmul_subset _ _) (hdW 1)⟩)
      rw [h7LocQ7_add_right hd01 (Disjoint.mono_right (support_zsmul_subset _ _) (hdW 2)),
        h7LocQ7_add_right (Disjoint.mono_right (support_zsmul_subset _ _) (hdW 0)) (Disjoint.mono_right (support_zsmul_subset _ _) (hdW 1)),
        h7LocQ7_zsmul_right _ (hdW 0), h7LocQ7_zsmul_right _ (hdW 1), h7LocQ7_zsmul_right _ (hdW 2)]
    rw [hW_sum, map_add, map_sum, map_sub,
      toZModPow5_log7_div_Z7 _ _ hspecB.2.2.1 hspecB.2.2.2,
      toZModPow5_log7_div_Z7 _ _ hspec0.2.2.1 hspec0.2.2.2]
    simp only [h7BaseDiv0BaseAltRat5, hB0, ↓reduceIte, map_mul, map_intCast, toZModPow5_h7LocQ7_base_WBasis]
    have hc : ∀ (D : Disk11),
        PadicInt.toZModPow 5 (PowerSeries.coeff (wAltOrd Q D) (wAltPSNum Q D)) =
          ((wAlt9LNum Q D).getD (wAltOrd Q D) 0 : ZMod (7 ^ 5)) ∧
        PadicInt.toZModPow 5 (PowerSeries.coeff (wAltOrd Q D) (wAltPSDen Q D)) =
          ((wAlt9LDen Q D).getD (wAltOrd Q D) 0 : ZMod (7 ^ 5)) := fun D =>
      ⟨congrArg (fun s : ModSerN 9 => s.coeff ⟨wAltOrd Q D, lt_of_le_of_lt (wAltOrd_le_four Q D) (by omega)⟩) (toModSerN9_wAlt Q D).1,
       congrArg (fun s : ModSerN 9 => s.coeff ⟨wAltOrd Q D, lt_of_le_of_lt (wAltOrd_le_four Q D) (by omega)⟩) (toModSerN9_wAlt Q D).2⟩
    rw [(hc B).1, (hc B).2, (hc .P0).1, (hc .P0).2]; ring

/-! ## Section 2: `baseOffsetQ7` Readout, 6 Vacant Lines `L1..L6`, and Unified `baseAltQ7` for All 11 Disks -/

/-- The 3 `ord_{P0} = 0` reference units expressing `baseOffsetQ7 = 3 • D0_altQ7 - RLineF ℚ_[7] 0`:
`uRef_Z = Z * L1 / L0^2`, `uRef_XZ = (X - Z) / L1`, `uRef_XYZ = (X - Y - Z) / L1`. -/
private noncomputable def uRef_Z : (Stage2.QfFuncField ℚ_[7])ˣ :=
  Stage2.toFuncFieldUnit 2 (Stage2.mulV 1 1 (Z_V1 ℚ_[7]) (L1_V1_b ℚ_[7])) (Stage2.mulV_ne_zero Z_V1_Q7_ne_zero L1_V1_Q7_ne) /
  Stage2.toFuncFieldUnit 2 (Stage2.mulV 1 1 (goldLine 0) (goldLine 0)) (Stage2.mulV_ne_zero (goldLine_ne_zero 0) (goldLine_ne_zero 0))

private noncomputable def uRef_XZ : (Stage2.QfFuncField ℚ_[7])ˣ :=
  Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1))
    (linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)) /
  Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne

private noncomputable def uRef_XYZ : (Stage2.QfFuncField ℚ_[7])ˣ :=
  Stage2.toFuncFieldUnit 1 (Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1))
    (linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)) /
  Stage2.toFuncFieldUnit 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne

private lemma divFunc_uRef_Z :
    Stage2.divFunc uRef_Z = baseAltQ7 .P1 + baseAltQ7 .P2 + baseOffsetQ7 := by
  apply Subtype.ext; change Stage2.divFuncRaw uRef_Z = _
  have hu : Stage2.divFuncRaw uRef_Z =
      Stage2.divHom 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero + Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne -
      (2 : ℤ) • Stage2.divHom 1 (goldLine 0) (goldLine_ne_zero 0) := by
    have h1 := Stage2.divHomRatio_val 2 _ _ (Stage2.mulV_ne_zero Z_V1_Q7_ne_zero L1_V1_Q7_ne)
      (Stage2.mulV_ne_zero (goldLine_ne_zero 0) (goldLine_ne_zero 0))
    have hm1 := Stage2.divHom_mulV 1 1 (Z_V1 ℚ_[7]) (L1_V1_b ℚ_[7]) Z_V1_Q7_ne_zero L1_V1_Q7_ne
    have hm2 := Stage2.divHom_mulV 1 1 (goldLine 0) (goldLine 0) (goldLine_ne_zero (F := ℚ_[7]) 0) (goldLine_ne_zero 0)
    change Stage2.divFuncRaw uRef_Z = _ at h1
    rw [h1, hm1, hm2, two_smul]
  have hL0 : Stage2.divHom 1 (goldLine 0) (goldLine_ne_zero 0) =
      Finsupp.single (Stage2.Place.inf .P0) 1 + RLineF ℚ_[7] 0 := by
    rw [RLineF, show Stage2.ptPlace (goldBasePt ℚ_[7] 0) = Stage2.Place.inf .P0 from Stage2.ptPlace_P0 ℚ_[7]]; abel
  rw [hu, divHom_Z_V1_pts, hL0]
  change _ = (Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 - D0_altQ7) +
    (Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 - D0_altQ7) + ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0)
  rw [D0_altQ7]; ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

private lemma divFunc_uRef_XZ :
    Stage2.divFunc uRef_XZ = baseAltQ7 .P1 + baseAltQ7 .P3 + baseAltQ7 .P4 + baseAltQ7 .P5 + baseOffsetQ7 := by
  apply Subtype.ext; change Stage2.divFuncRaw uRef_XZ = _
  have hu : Stage2.divFuncRaw uRef_XZ =
      Stage2.divHom 1 (Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1))
        (linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)) -
      Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne := by
    ext v; simp only [uRef_XZ, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
  rw [hu, divHom_certLineXmZ_Q7]
  change _ = (Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 - D0_altQ7) +
    (Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 - D0_altQ7) +
    (Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 - D0_altQ7) +
    (Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 - D0_altQ7) + ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0)
  rw [D0_altQ7]; ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

private lemma divFunc_uRef_XYZ :
    Stage2.divFunc uRef_XYZ = (2 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3 + baseAltQ7 .P6 + baseOffsetQ7 := by
  apply Subtype.ext; change Stage2.divFuncRaw uRef_XYZ = _
  have hu : Stage2.divFuncRaw uRef_XYZ =
      Stage2.divHom 1 (Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1))
        (linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)) -
      Stage2.divHom 1 (L1_V1_b ℚ_[7]) L1_V1_Q7_ne := by
    ext v; simp only [uRef_XYZ, Stage2.divHom, Stage2.divFuncRaw_apply, Stage2.ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
  rw [hu, divHom_certLineXmYmZ_Q7]
  change _ = (2 : ℤ) • (Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 - D0_altQ7) +
    (Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 - D0_altQ7) +
    (Finsupp.single (Stage2.ptPlace (diskParamPt .P6 0)) 1 - D0_altQ7) + ((3 : ℤ) • D0_altQ7 - RLineF ℚ_[7] 0)
  rw [D0_altQ7]; ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring

/-- Computable mod-`7^5` tiny pairing `h7LocQ7 (tinyDiv [(B, m, 0)]) baseOffsetQ7` (all 11 disks `B`!). -/
def h7TinyBaseOffset5 (B : Disk11) (m : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  let c := coords9L B; let x := c.1; let y := c.2.1; let z := c.2.2
  let l1 := add9L (add9L x y) z
  match B with
  | .P1 =>
    intModSerN4 (dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L (sub9L x y) z)) (ofList9 l1)) m -
    2 * h7TinyBaseAltRat5 .P2 .P1 m - h7TinyBaseAltRat5 .P3 .P1 m - h7TinyBaseAltRat5 .P6 .P1 m
  | .P3 =>
    let l0 := add9L y (scale9L 3 z)
    intModSerN4 (dlogModSerN4_of_N9 0 (by omega) (ofList9 (mul9L z l1)) (ofList9 (mul9L l0 l0))) m -
    h7TinyBaseAltRat5 .P1 .P3 m - h7TinyBaseAltRat5 .P2 .P3 m
  | _ =>
    if B = .P4 ∨ B = .P5 then
      intModSerN4 (dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L (sub9L x y) z)) (ofList9 l1)) m -
      2 * h7TinyBaseAltRat5 .P2 B m - h7TinyBaseAltRat5 .P3 B m - h7TinyBaseAltRat5 .P6 B m
    else
      intModSerN4 (dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L x z)) (ofList9 l1)) m -
      h7TinyBaseAltRat5 .P1 B m - h7TinyBaseAltRat5 .P3 B m - h7TinyBaseAltRat5 .P4 B m - h7TinyBaseAltRat5 .P5 B m

/-- Computable mod-`7^5` base-base pairing `h7LocQ7 (baseDiv0Q7 B) baseOffsetQ7` (all 11 disks `B`!). -/
def h7BaseDiv0BaseOffset5 (B : Disk11) : ZMod (7 ^ 5) :=
  if B = .P0 then 0 else
  let c := coords9L B; let x := c.1; let y := c.2.1; let z := c.2.2
  let l1 := add9L (add9L x y) z
  let c0 := coords9L .P0; let x0 := c0.1; let y0 := c0.2.1; let z0 := c0.2.2
  let l1_0 := add9L (add9L x0 y0) z0
  match B with
  | .P1 | .P4 | .P5 =>
    let nB : ZMod (7 ^ 5) := ((sub9L (sub9L x y) z).getD 0 0 : ZMod (7 ^ 5))
    let dB : ZMod (7 ^ 5) := (l1.getD 0 0 : ZMod (7 ^ 5))
    let n0 : ZMod (7 ^ 5) := ((sub9L (sub9L x0 y0) z0).getD 0 0 : ZMod (7 ^ 5))
    let d0 : ZMod (7 ^ 5) := (l1_0.getD 0 0 : ZMod (7 ^ 5))
    log7Mod5 (nB * dB⁻¹) - log7Mod5 (n0 * d0⁻¹) -
    2 * h7BaseDiv0BaseAltRat5 .P2 B - h7BaseDiv0BaseAltRat5 .P3 B - h7BaseDiv0BaseAltRat5 .P6 B
  | .P3 =>
    let l0 := add9L y (scale9L 3 z); let l0_0 := add9L y0 (scale9L 3 z0)
    let nB : ZMod (7 ^ 5) := ((mul9L z l1).getD 0 0 : ZMod (7 ^ 5))
    let dB : ZMod (7 ^ 5) := ((mul9L l0 l0).getD 0 0 : ZMod (7 ^ 5))
    let n0 : ZMod (7 ^ 5) := ((mul9L z0 l1_0).getD 2 0 : ZMod (7 ^ 5))
    let d0 : ZMod (7 ^ 5) := ((mul9L l0_0 l0_0).getD 2 0 : ZMod (7 ^ 5))
    log7Mod5 (nB * dB⁻¹) - log7Mod5 (n0 * d0⁻¹) -
    h7BaseDiv0BaseAltRat5 .P1 B - h7BaseDiv0BaseAltRat5 .P2 B
  | _ =>
    let nB : ZMod (7 ^ 5) := ((sub9L x z).getD 0 0 : ZMod (7 ^ 5))
    let dB : ZMod (7 ^ 5) := (l1.getD 0 0 : ZMod (7 ^ 5))
    let n0 : ZMod (7 ^ 5) := ((sub9L x0 z0).getD 0 0 : ZMod (7 ^ 5))
    let d0 : ZMod (7 ^ 5) := (l1_0.getD 0 0 : ZMod (7 ^ 5))
    log7Mod5 (nB * dB⁻¹) - log7Mod5 (n0 * d0⁻¹) -
    h7BaseDiv0BaseAltRat5 .P1 B - h7BaseDiv0BaseAltRat5 .P3 B - h7BaseDiv0BaseAltRat5 .P4 B - h7BaseDiv0BaseAltRat5 .P5 B

private lemma ptLaurentEmb_uRef (B : Disk11) (m : ℤ_[7]) :
    (ptLaurentEmb B m uRef_XZ.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec B).xPS - (diskSpec B).zPS))) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS)))) ∧
    (ptLaurentEmb B m uRef_XYZ.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec B).xPS - (diskSpec B).yPS - (diskSpec B).zPS))) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS)))) ∧
    (ptLaurentEmb B m uRef_Z.val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec B).zPS * ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS)))) /
      HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (((diskSpec B).yPS + 3 * (diskSpec B).zPS) ^ 2)))) := by
  refine ⟨?_, ?_, ?_⟩
  · let A : Stage2.V 1 ℤ_[7] := Stage2.linFormV1 1 0 (-1); let C : Stage2.V 1 ℤ_[7] := L1_V1_b ℤ_[7]
    have hA : Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) = Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) A := by
      ext t; simp [A, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
    have hC : L1_V1_b ℚ_[7] = Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) C := by
      ext t; simp [C, L1_V1_b, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
    have hA_ne : Stage2.linFormV1 (1 : ℚ_[7]) 0 (-1) ≠ 0 :=
      linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)
    have hu : uRef_XZ = Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) A) (hA ▸ hA_ne) /
        Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) C) (hC ▸ L1_V1_Q7_ne) := by
      ext; simp only [uRef_XZ, Stage2.toFuncFieldUnit, Units.val_div_eq_div_val, Units.val_mk0, hA, hC]
    rw [hu, ptLaurentEmb_toFuncField_div_Z7]; dsimp only [A, C, L1_V1_b]
    rw [evalV_PS_linFormV1, evalV_PS_linFormV1]; simp [sub_eq_add_neg]
  · let A : Stage2.V 1 ℤ_[7] := Stage2.linFormV1 1 (-1) (-1); let C : Stage2.V 1 ℤ_[7] := L1_V1_b ℤ_[7]
    have hA : Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1) = Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) A := by
      ext t; simp [A, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
    have hC : L1_V1_b ℚ_[7] = Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) C := by
      ext t; simp [C, L1_V1_b, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
    have hA_ne : Stage2.linFormV1 (1 : ℚ_[7]) (-1) (-1) ≠ 0 :=
      linFormV1_ne_Q7 (x := 1) (y := 0) (z := 0) (by unfold qfPoly; ring) (by norm_num)
    have hu : uRef_XYZ = Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) A) (hA ▸ hA_ne) /
        Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) C) (hC ▸ L1_V1_Q7_ne) := by
      ext; simp only [uRef_XYZ, Stage2.toFuncFieldUnit, Units.val_div_eq_div_val, Units.val_mk0, hA, hC]
    rw [hu, ptLaurentEmb_toFuncField_div_Z7]; dsimp only [A, C, L1_V1_b]
    rw [evalV_PS_linFormV1, evalV_PS_linFormV1]; simp [sub_eq_add_neg]
  · let A : Stage2.V 2 ℤ_[7] := Stage2.mulV 1 1 (Stage2.linFormV1 0 0 1) (L1_V1_b ℤ_[7])
    let C : Stage2.V 2 ℤ_[7] := Stage2.mulV 1 1 (goldLine 0) (goldLine 0)
    have hA : Stage2.mulV 1 1 (Z_V1 ℚ_[7]) (L1_V1_b ℚ_[7]) = Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) A := by
      dsimp only [A]; rw [Stage2.mapV_mulV (d1 := 1) (d2 := 1)]
      have h1 : Z_V1 ℚ_[7] = Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.linFormV1 0 0 1) := by
        ext t; simp [Z_V1, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
      have h2 : L1_V1_b ℚ_[7] = Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (L1_V1_b ℤ_[7]) := by
        ext t; simp [L1_V1_b, Stage2.linFormV1, Stage2.mapV, Stage2.monToV]
      rw [h1, h2]
    have hC : Stage2.mulV 1 1 (goldLine (R := ℚ_[7]) 0) (goldLine 0) = Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) C := by
      dsimp only [C]; rw [Stage2.mapV_mulV (d1 := 1) (d2 := 1)]
      have h1 : goldLine (R := ℚ_[7]) 0 = Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (goldLine 0) := by
        ext t; simp [goldLine, Stage2.mapV]
      rw [h1]
    have hu : uRef_Z = Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) A)
          (hA ▸ Stage2.mulV_ne_zero Z_V1_Q7_ne_zero L1_V1_Q7_ne) /
        Stage2.toFuncFieldUnit 2 (Stage2.mapV 2 (algebraMap ℤ_[7] ℚ_[7]) C)
          (hC ▸ Stage2.mulV_ne_zero (goldLine_ne_zero 0) (goldLine_ne_zero 0)) := by
      ext; simp only [uRef_Z, Stage2.toFuncFieldUnit, Units.val_div_eq_div_val, Units.val_mk0, hA, hC]
    rw [hu, ptLaurentEmb_toFuncField_div_Z7]; dsimp only [A, C, L1_V1_b]
    rw [evalV_PS_mulV 1 1, evalV_PS_mulV 1 1, evalV_PS_linFormV1, evalV_PS_linFormV1, ← goldLinePS_eq_evalV_PS 0 B]
    simp [goldLinePS, sq]

private lemma toZMod_coeff0_ofList9 (p : PowerSeries ℤ_[7]) (l : List ℕ)
    (hp : toModSerN 9 p = ofList9 l) (h7 : Nat.mod (l.getD 0 0) 7 ≠ 0) :
    PadicInt.toZMod (PowerSeries.coeff 0 p) ≠ 0 := by
  rw [← toZMod_comp_toZModPow 5 (by omega)]
  have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 p) = (l.getD 0 0 : ZMod (7 ^ 5)) :=
    congrArg (fun s : ModSerN 9 => s.coeff ⟨0, by omega⟩) hp
  rw [hc]; intro h0; rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
  exact h7 (Nat.mod_eq_zero_of_dvd h0)

/-- Exact mod-`7^5` tiny pairing `h7LocQ7 (tinyDiv [(B, m1, m0)]) baseOffsetQ7` for ALL 11 disks `B`! -/
theorem toZModPow5_h7LocQ7_tiny_baseOffset (B : Disk11) (m1 m0 : ℤ_[7]) :
    PadicInt.toZModPow 5 (h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ baseOffsetQ7) =
      h7TinyBaseOffset5 B (PadicInt.toZModPow 5 m1) - h7TinyBaseOffset5 B (PadicInt.toZModPow 5 m0) := by
  rcases toModSerN9_coords B with ⟨hx, hy, hz⟩
  rcases ofList9_coords9L B with ⟨lx, ly, lz⟩
  rw [← lx] at hx; rw [← ly] at hy; rw [← lz] at hz
  have hL1 : toModSerN 9 ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS) =
      ofList9 (add9L (add9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2) := by
    simp only [map_add, hx, hy, hz, ofList9_add]
  have hXZ : toModSerN 9 ((diskSpec B).xPS - (diskSpec B).zPS) = ofList9 (sub9L (coords9L B).1 (coords9L B).2.2) := by
    simp only [map_sub, hx, hz, ofList9_sub]
  have hXYZ : toModSerN 9 ((diskSpec B).xPS - (diskSpec B).yPS - (diskSpec B).zPS) =
      ofList9 (sub9L (sub9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2) := by
    simp only [map_sub, hx, hy, hz, ofList9_sub]
  have hZ : toModSerN 9 ((diskSpec B).zPS * ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS)) =
      ofList9 (mul9L (coords9L B).2.2 (add9L (add9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2)) := by
    simp only [map_mul, map_add, hx, hy, hz, ofList9_mul, ofList9_add]
  have hL02 : toModSerN 9 (((diskSpec B).yPS + 3 * (diskSpec B).zPS) ^ 2) =
      ofList9 (mul9L (add9L (coords9L B).2.1 (scale9L 3 (coords9L B).2.2))
                     (add9L (coords9L B).2.1 (scale9L 3 (coords9L B).2.2))) := by
    simp only [sq, map_mul, map_add, map_ofNat, hy, hz, ofList9_mul, ofList9_add, ofList9_scale, Nat.cast_ofNat]
  have do_XYZ : B = .P1 ∨ B = .P4 ∨ B = .P5 →
      PadicInt.toZModPow 5 (h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ baseOffsetQ7) =
      (intModSerN4 (dlogModSerN4_of_N9 0 (by omega)
        (ofList9 (sub9L (sub9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2))
        (ofList9 (add9L (add9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2))) (PadicInt.toZModPow 5 m1) -
       2 * h7TinyBaseAltRat5 .P2 B (PadicInt.toZModPow 5 m1) -
       h7TinyBaseAltRat5 .P3 B (PadicInt.toZModPow 5 m1) -
       h7TinyBaseAltRat5 .P6 B (PadicInt.toZModPow 5 m1)) -
      (intModSerN4 (dlogModSerN4_of_N9 0 (by omega)
        (ofList9 (sub9L (sub9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2))
        (ofList9 (add9L (add9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2))) (PadicInt.toZModPow 5 m0) -
       2 * h7TinyBaseAltRat5 .P2 B (PadicInt.toZModPow 5 m0) -
       h7TinyBaseAltRat5 .P3 B (PadicInt.toZModPow 5 m0) -
       h7TinyBaseAltRat5 .P6 B (PadicInt.toZModPow 5 m0)) := fun hB => by
    have hne2 : B ≠ .P2 := by rcases hB with rfl | rfl | rfl <;> decide
    have hne3 : B ≠ .P3 := by rcases hB with rfl | rfl | rfl <;> decide
    have hne6 : B ≠ .P6 := by rcases hB with rfl | rfl | rfl <;> decide
    have huN : PadicInt.toZMod (PowerSeries.coeff 0 ((diskSpec B).xPS - (diskSpec B).yPS - (diskSpec B).zPS)) ≠ 0 :=
      toZMod_coeff0_ofList9 _ _ hXYZ (by rcases hB with rfl | rfl | rfl <;> decide +kernel)
    have huD : PadicInt.toZMod (PowerSeries.coeff 0 ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS)) ≠ 0 :=
      toZMod_coeff0_ofList9 _ _ hL1 (by rcases hB with rfl | rfl | rfl <;> decide +kernel)
    have hdiv := h7LocQ7_divFunc_tinyDiv1_of_divXPowPS B uRef_XYZ 0 _ _ (fun _ h => by omega) (fun _ h => by omega)
      huN huD (fun m => (ptLaurentEmb_uRef B m).2.1) m1 m0
    have hrel : baseOffsetQ7 = Stage2.divFunc uRef_XYZ - ((2 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3 + baseAltQ7 .P6) := by
      rw [divFunc_uRef_XYZ]; abel
    have hd2 := disjoint_tinyDiv1_baseAltQ7 B .P2 hne2 m1 m0
    have hd3 := disjoint_tinyDiv1_baseAltQ7 B .P3 hne3 m1 m0
    have hd6 := disjoint_tinyDiv1_baseAltQ7 B .P6 hne6 m1 m0
    have hd23 : Disjoint (tinyDiv [(B, m1, m0)]).support ((2 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3).1.support :=
      Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨Disjoint.mono_right (support_zsmul_subset _ _) hd2, hd3⟩)
    have hd236 : Disjoint (tinyDiv [(B, m1, m0)]).support ((2 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3 + baseAltQ7 .P6).1.support :=
      Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd23, hd6⟩)
    rw [hrel, h7LocQ7_sub_right hdiv.1.symm hd236, h7LocQ7_symm _ (Stage2.divFunc uRef_XYZ), hdiv.2,
      h7LocQ7_add_right hd23 hd6, h7LocQ7_add_right (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd2) hd3, h7LocQ7_zsmul_right _ hd2]
    rw [map_sub, map_sub, toZModPow5_intPS_eq_intModSerN4, toZModPow5_intPS_eq_intModSerN4,
      toModSerN4_dlog_divXPowPS 0 (by omega) _ _ _ _ huN huD, hXYZ, hL1, map_add, map_add, map_mul, map_intCast, Int.cast_ofNat,
      (h7LocQ7_tiny_baseAlt_rat .P2 (by simp [IsRatDisk]) B hne2 m1 m0).2,
      (h7LocQ7_tiny_baseAlt_rat .P3 (by simp [IsRatDisk]) B hne3 m1 m0).2,
      (h7LocQ7_tiny_baseAlt_rat .P6 (by simp [IsRatDisk]) B hne6 m1 m0).2]; ring
  have do_XZ : B ≠ .P1 ∧ B ≠ .P3 ∧ B ≠ .P4 ∧ B ≠ .P5 →
      PadicInt.toZModPow 5 (h7LocQ7 ⟨tinyDiv [(B, m1, m0)], degDiv_tinyDiv _⟩ baseOffsetQ7) =
      (intModSerN4 (dlogModSerN4_of_N9 0 (by omega)
        (ofList9 (sub9L (coords9L B).1 (coords9L B).2.2))
        (ofList9 (add9L (add9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2))) (PadicInt.toZModPow 5 m1) -
       h7TinyBaseAltRat5 .P1 B (PadicInt.toZModPow 5 m1) - h7TinyBaseAltRat5 .P3 B (PadicInt.toZModPow 5 m1) -
       h7TinyBaseAltRat5 .P4 B (PadicInt.toZModPow 5 m1) - h7TinyBaseAltRat5 .P5 B (PadicInt.toZModPow 5 m1)) -
      (intModSerN4 (dlogModSerN4_of_N9 0 (by omega)
        (ofList9 (sub9L (coords9L B).1 (coords9L B).2.2))
        (ofList9 (add9L (add9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2))) (PadicInt.toZModPow 5 m0) -
       h7TinyBaseAltRat5 .P1 B (PadicInt.toZModPow 5 m0) - h7TinyBaseAltRat5 .P3 B (PadicInt.toZModPow 5 m0) -
       h7TinyBaseAltRat5 .P4 B (PadicInt.toZModPow 5 m0) - h7TinyBaseAltRat5 .P5 B (PadicInt.toZModPow 5 m0)) := fun ⟨hne1, hne3, hne4, hne5⟩ => by
    have huN : PadicInt.toZMod (PowerSeries.coeff 0 ((diskSpec B).xPS - (diskSpec B).zPS)) ≠ 0 :=
      toZMod_coeff0_ofList9 _ _ hXZ (by cases B <;> first | exact absurd rfl hne1 | exact absurd rfl hne3 | exact absurd rfl hne4 | exact absurd rfl hne5 | decide +kernel)
    have huD : PadicInt.toZMod (PowerSeries.coeff 0 ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS)) ≠ 0 :=
      toZMod_coeff0_ofList9 _ _ hL1 (by cases B <;> decide +kernel)
    have hdiv := h7LocQ7_divFunc_tinyDiv1_of_divXPowPS B uRef_XZ 0 _ _ (fun _ h => by omega) (fun _ h => by omega)
      huN huD (fun m => (ptLaurentEmb_uRef B m).1) m1 m0
    have hrel : baseOffsetQ7 = Stage2.divFunc uRef_XZ - (baseAltQ7 .P1 + baseAltQ7 .P3 + baseAltQ7 .P4 + baseAltQ7 .P5) := by
      rw [divFunc_uRef_XZ]; abel
    have hd1 := disjoint_tinyDiv1_baseAltQ7 B .P1 hne1 m1 m0
    have hd3 := disjoint_tinyDiv1_baseAltQ7 B .P3 hne3 m1 m0
    have hd4 := disjoint_tinyDiv1_baseAltQ7 B .P4 hne4 m1 m0
    have hd5 := disjoint_tinyDiv1_baseAltQ7 B .P5 hne5 m1 m0
    have hd13 : Disjoint (tinyDiv [(B, m1, m0)]).support (baseAltQ7 .P1 + baseAltQ7 .P3).1.support :=
      Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd1, hd3⟩)
    have hd134 : Disjoint (tinyDiv [(B, m1, m0)]).support (baseAltQ7 .P1 + baseAltQ7 .P3 + baseAltQ7 .P4).1.support :=
      Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd13, hd4⟩)
    have hd1345 : Disjoint (tinyDiv [(B, m1, m0)]).support (baseAltQ7 .P1 + baseAltQ7 .P3 + baseAltQ7 .P4 + baseAltQ7 .P5).1.support :=
      Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd134, hd5⟩)
    rw [hrel, h7LocQ7_sub_right hdiv.1.symm hd1345, h7LocQ7_symm _ (Stage2.divFunc uRef_XZ), hdiv.2,
      h7LocQ7_add_right hd134 hd5, h7LocQ7_add_right hd13 hd4, h7LocQ7_add_right hd1 hd3]
    rw [map_sub, map_sub, toZModPow5_intPS_eq_intModSerN4, toZModPow5_intPS_eq_intModSerN4,
      toModSerN4_dlog_divXPowPS 0 (by omega) _ _ _ _ huN huD, hXZ, hL1, map_add, map_add, map_add,
      (h7LocQ7_tiny_baseAlt_rat .P1 (by simp [IsRatDisk]) B hne1 m1 m0).2,
      (h7LocQ7_tiny_baseAlt_rat .P3 (by simp [IsRatDisk]) B hne3 m1 m0).2,
      (h7LocQ7_tiny_baseAlt_rat .P4 (by simp [IsRatDisk]) B hne4 m1 m0).2,
      (h7LocQ7_tiny_baseAlt_rat .P5 (by simp [IsRatDisk]) B hne5 m1 m0).2]; ring
  cases B with
  | P1 => exact do_XYZ (Or.inl rfl)
  | P4 => simpa [h7TinyBaseOffset5] using do_XYZ (Or.inr (Or.inl rfl))
  | P5 => simpa [h7TinyBaseOffset5] using do_XYZ (Or.inr (Or.inr rfl))
  | P3 =>
    have huN : PadicInt.toZMod (PowerSeries.coeff 0 ((diskSpec .P3).zPS * ((diskSpec .P3).xPS + (diskSpec .P3).yPS + (diskSpec .P3).zPS))) ≠ 0 :=
      toZMod_coeff0_ofList9 _ _ hZ (by decide +kernel)
    have huD : PadicInt.toZMod (PowerSeries.coeff 0 (((diskSpec .P3).yPS + 3 * (diskSpec .P3).zPS) ^ 2)) ≠ 0 :=
      toZMod_coeff0_ofList9 _ _ hL02 (by decide +kernel)
    have hdiv := h7LocQ7_divFunc_tinyDiv1_of_divXPowPS .P3 uRef_Z 0 _ _ (fun _ h => by omega) (fun _ h => by omega)
      huN huD (fun m => (ptLaurentEmb_uRef .P3 m).2.2) m1 m0
    have hrel : baseOffsetQ7 = Stage2.divFunc uRef_Z - (baseAltQ7 .P1 + baseAltQ7 .P2) := by rw [divFunc_uRef_Z]; abel
    have hd1 := disjoint_tinyDiv1_baseAltQ7 .P3 .P1 (by decide) m1 m0
    have hd2 := disjoint_tinyDiv1_baseAltQ7 .P3 .P2 (by decide) m1 m0
    have hd12 : Disjoint (tinyDiv [(.P3, m1, m0)]).support (baseAltQ7 .P1 + baseAltQ7 .P2).1.support :=
      Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩)
    rw [hrel, h7LocQ7_sub_right hdiv.1.symm hd12, h7LocQ7_symm _ (Stage2.divFunc uRef_Z), hdiv.2, h7LocQ7_add_right hd1 hd2]
    rw [map_sub, map_sub, toZModPow5_intPS_eq_intModSerN4, toZModPow5_intPS_eq_intModSerN4,
      toModSerN4_dlog_divXPowPS 0 (by omega) _ _ _ _ huN huD, hZ, hL02, map_add,
      (h7LocQ7_tiny_baseAlt_rat .P1 (by simp [IsRatDisk]) .P3 (by decide) m1 m0).2,
      (h7LocQ7_tiny_baseAlt_rat .P2 (by simp [IsRatDisk]) .P3 (by decide) m1 m0).2]
    unfold h7TinyBaseOffset5; dsimp only; ring
  | P0 => simpa [h7TinyBaseOffset5] using do_XZ ⟨by decide, by decide, by decide, by decide⟩
  | P2 => simpa [h7TinyBaseOffset5] using do_XZ ⟨by decide, by decide, by decide, by decide⟩
  | P6 => simpa [h7TinyBaseOffset5] using do_XZ ⟨by decide, by decide, by decide, by decide⟩
  | V0 => simpa [h7TinyBaseOffset5] using do_XZ ⟨by decide, by decide, by decide, by decide⟩
  | V1 => simpa [h7TinyBaseOffset5] using do_XZ ⟨by decide, by decide, by decide, by decide⟩
  | V2 => simpa [h7TinyBaseOffset5] using do_XZ ⟨by decide, by decide, by decide, by decide⟩
  | V3 => simpa [h7TinyBaseOffset5] using do_XZ ⟨by decide, by decide, by decide, by decide⟩

/-- Exact `QcSeries` (with `c 0 = 0`) for `m ↦ h7LocQ7 (tinyDiv [(B, m0 + m * sTilde(7m), m0)]) baseOffsetQ7` (all 11 disks!). -/
noncomputable def qcSeries_tiny_baseOffset (B : Disk11) (m0 : ℤ_[7])
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    let sTilde := divXPowPS 1 s (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rwa [PowerSeries.coeff_zero_eq_constantCoeff])
    QcSeries (fun m => h7LocQ7 ⟨tinyDiv [(B, m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde, m0)], degDiv_tinyDiv _⟩ baseOffsetQ7) :=
  let sTilde := divXPowPS 1 s (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rwa [PowerSeries.coeff_zero_eq_constantCoeff])
  let hL1u : PadicInt.toZMod (PowerSeries.constantCoeff ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    rcases toModSerN9_coords B with ⟨hx, hy, hz⟩; rcases ofList9_coords9L B with ⟨lx, ly, lz⟩
    rw [← lx] at hx; rw [← ly] at hy; rw [← lz] at hz
    exact toZMod_coeff0_ofList9 _ (add9L (add9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2)
      (by simp only [map_add, hx, hy, hz, ofList9_add]) (by cases B <;> decide +kernel)
  if hB145 : B = .P1 ∨ B = .P4 ∨ B = .P5 then
    let pN := (diskSpec B).xPS - (diskSpec B).yPS - (diskSpec B).zPS
    let pD := (diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS
    have hpN : PadicInt.toZMod (PowerSeries.constantCoeff pN) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      rcases toModSerN9_coords B with ⟨hx, hy, hz⟩; rcases ofList9_coords9L B with ⟨lx, ly, lz⟩
      rw [← lx] at hx; rw [← ly] at hy; rw [← lz] at hz
      exact toZMod_coeff0_ofList9 _ (sub9L (sub9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2)
        (by simp only [pN, map_sub, hx, hy, hz, ofList9_sub]) (by rcases hB145 with rfl | rfl | rfl <;> decide +kernel)
    let qN := divXPowPS 0 pN (fun _ h => by omega)
    let qD := divXPowPS 0 pD (fun _ h => by omega)
    have hqN : PadicInt.toZMod (PowerSeries.constantCoeff qN) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add, PowerSeries.coeff_zero_eq_constantCoeff]; exact hpN
    have hqD : PadicInt.toZMod (PowerSeries.constantCoeff qD) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add, PowerSeries.coeff_zero_eq_constantCoeff]; exact hL1u
    let dlog := derivPS qN * invUnitPS qN hqN - derivPS qD * invUnitPS qD hqD
    have hne2 : B ≠ .P2 := by rcases hB145 with rfl | rfl | rfl <;> decide
    have hne3 : B ≠ .P3 := by rcases hB145 with rfl | rfl | rfl <;> decide
    have hne6 : B ≠ .P6 := by rcases hB145 with rfl | rfl | rfl <;> decide
    (((QcSeries.ofIntPSShiftedComp dlog m0 s hs).sub
      ((qcSeries_tiny_baseAlt_rat .P2 (by simp [IsRatDisk]) B hne2 m0 s hs).zsmul 2)).sub
      (qcSeries_tiny_baseAlt_rat .P3 (by simp [IsRatDisk]) B hne3 m0 s hs)).sub
      (qcSeries_tiny_baseAlt_rat .P6 (by simp [IsRatDisk]) B hne6 m0 s hs)
    |>.cast (by
      funext m
      have hdiv := h7LocQ7_divFunc_tinyDiv1_of_divXPowPS B uRef_XYZ 0 pN pD (fun _ h => by omega) (fun _ h => by omega)
        (by rwa [PowerSeries.coeff_zero_eq_constantCoeff]) (by rwa [PowerSeries.coeff_zero_eq_constantCoeff])
        (fun x => (ptLaurentEmb_uRef B x).2.1) (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0
      have hrel : baseOffsetQ7 = Stage2.divFunc uRef_XYZ - ((2 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3 + baseAltQ7 .P6) := by
        rw [divFunc_uRef_XYZ]; abel
      have hd2 := disjoint_tinyDiv1_baseAltQ7 B .P2 hne2 (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0
      have hd3 := disjoint_tinyDiv1_baseAltQ7 B .P3 hne3 (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0
      have hd6 := disjoint_tinyDiv1_baseAltQ7 B .P6 hne6 (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0
      have hd23 : Disjoint (tinyDiv [(B, m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde, m0)]).support
          ((2 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3).1.support :=
        Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨Disjoint.mono_right (support_zsmul_subset (2 : ℤ) (baseAltQ7 .P2).1) hd2, hd3⟩)
      have hd236 : Disjoint (tinyDiv [(B, m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde, m0)]).support
          ((2 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3 + baseAltQ7 .P6).1.support :=
        Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd23, hd6⟩)
      rw [hrel, h7LocQ7_sub_right hdiv.1.symm hd236, h7LocQ7_symm _ (Stage2.divFunc uRef_XYZ), hdiv.2,
        h7LocQ7_add_right hd23 hd6, h7LocQ7_add_right (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) (baseAltQ7 .P2).1) hd2) hd3, h7LocQ7_zsmul_right _ hd2]
      dsimp only [dlog, qN, qD, sTilde]; simp only [Int.cast_ofNat]; ring)
  else if hB3 : B = .P3 then
    let pN := (diskSpec B).zPS * ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS)
    let pD := ((diskSpec B).yPS + 3 * (diskSpec B).zPS) ^ 2
    have hpN : PadicInt.toZMod (PowerSeries.constantCoeff pN) ≠ 0 := by
      subst hB3; rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      rcases toModSerN9_coords .P3 with ⟨hx, hy, hz⟩; rcases ofList9_coords9L .P3 with ⟨lx, ly, lz⟩
      rw [← lx] at hx; rw [← ly] at hy; rw [← lz] at hz
      exact toZMod_coeff0_ofList9 _ (mul9L (coords9L .P3).2.2 (add9L (add9L (coords9L .P3).1 (coords9L .P3).2.1) (coords9L .P3).2.2))
        (by simp only [pN, map_mul, map_add, hx, hy, hz, ofList9_mul, ofList9_add]) (by decide +kernel)
    have hpD : PadicInt.toZMod (PowerSeries.constantCoeff pD) ≠ 0 := by
      subst hB3; rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      rcases toModSerN9_coords .P3 with ⟨hx, hy, hz⟩; rcases ofList9_coords9L .P3 with ⟨lx, ly, lz⟩
      rw [← lx] at hx; rw [← ly] at hy; rw [← lz] at hz
      exact toZMod_coeff0_ofList9 _ (mul9L (add9L (coords9L .P3).2.1 (scale9L 3 (coords9L .P3).2.2))
        (add9L (coords9L .P3).2.1 (scale9L 3 (coords9L .P3).2.2)))
        (by simp only [pD, sq, map_mul, map_add, map_ofNat, hy, hz, ofList9_mul, ofList9_add, ofList9_scale, Nat.cast_ofNat]) (by decide +kernel)
    let qN := divXPowPS 0 pN (fun _ h => by omega)
    let qD := divXPowPS 0 pD (fun _ h => by omega)
    have hqN : PadicInt.toZMod (PowerSeries.constantCoeff qN) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add, PowerSeries.coeff_zero_eq_constantCoeff]; exact hpN
    have hqD : PadicInt.toZMod (PowerSeries.constantCoeff qD) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add, PowerSeries.coeff_zero_eq_constantCoeff]; exact hpD
    let dlog := derivPS qN * invUnitPS qN hqN - derivPS qD * invUnitPS qD hqD
    have hne1 : B ≠ .P1 := by subst hB3; decide
    have hne2 : B ≠ .P2 := by subst hB3; decide
    ((QcSeries.ofIntPSShiftedComp dlog m0 s hs).sub
      (qcSeries_tiny_baseAlt_rat .P1 (by simp [IsRatDisk]) B hne1 m0 s hs)).sub
      (qcSeries_tiny_baseAlt_rat .P2 (by simp [IsRatDisk]) B hne2 m0 s hs)
    |>.cast (by
      funext m
      have hdiv := h7LocQ7_divFunc_tinyDiv1_of_divXPowPS B uRef_Z 0 pN pD (fun _ h => by omega) (fun _ h => by omega)
        (by rwa [PowerSeries.coeff_zero_eq_constantCoeff]) (by rwa [PowerSeries.coeff_zero_eq_constantCoeff])
        (fun x => (ptLaurentEmb_uRef B x).2.2) (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0
      have hrel : baseOffsetQ7 = Stage2.divFunc uRef_Z - (baseAltQ7 .P1 + baseAltQ7 .P2) := by rw [divFunc_uRef_Z]; abel
      have hd1 := disjoint_tinyDiv1_baseAltQ7 B .P1 hne1 (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0
      have hd2 := disjoint_tinyDiv1_baseAltQ7 B .P2 hne2 (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0
      have hd12 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩)
      rw [hrel, h7LocQ7_sub_right hdiv.1.symm hd12, h7LocQ7_symm _ (Stage2.divFunc uRef_Z), hdiv.2, h7LocQ7_add_right hd1 hd2]
      dsimp only [dlog, qN, qD, sTilde]; ring)
  else
    let pN := (diskSpec B).xPS - (diskSpec B).zPS
    let pD := (diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS
    have hne1 : B ≠ .P1 := fun h => hB145 (Or.inl h)
    have hne4 : B ≠ .P4 := fun h => hB145 (Or.inr (Or.inl h))
    have hne5 : B ≠ .P5 := fun h => hB145 (Or.inr (Or.inr h))
    have hpN : PadicInt.toZMod (PowerSeries.constantCoeff pN) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      rcases toModSerN9_coords B with ⟨hx, hy, hz⟩; rcases ofList9_coords9L B with ⟨lx, ly, lz⟩
      rw [← lx] at hx; rw [← ly] at hy; rw [← lz] at hz
      exact toZMod_coeff0_ofList9 _ (sub9L (coords9L B).1 (coords9L B).2.2)
        (by simp only [pN, map_sub, hx, hz, ofList9_sub])
        (by cases B <;> first | exact absurd rfl hne1 | exact absurd rfl hB3 | exact absurd rfl hne4 | exact absurd rfl hne5 | decide +kernel)
    let qN := divXPowPS 0 pN (fun _ h => by omega)
    let qD := divXPowPS 0 pD (fun _ h => by omega)
    have hqN : PadicInt.toZMod (PowerSeries.constantCoeff qN) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add, PowerSeries.coeff_zero_eq_constantCoeff]; exact hpN
    have hqD : PadicInt.toZMod (PowerSeries.constantCoeff qD) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_divXPowPS, zero_add, PowerSeries.coeff_zero_eq_constantCoeff]; exact hL1u
    let dlog := derivPS qN * invUnitPS qN hqN - derivPS qD * invUnitPS qD hqD
    ((((QcSeries.ofIntPSShiftedComp dlog m0 s hs).sub
      (qcSeries_tiny_baseAlt_rat .P1 (by simp [IsRatDisk]) B hne1 m0 s hs)).sub
      (qcSeries_tiny_baseAlt_rat .P3 (by simp [IsRatDisk]) B hB3 m0 s hs)).sub
      (qcSeries_tiny_baseAlt_rat .P4 (by simp [IsRatDisk]) B hne4 m0 s hs)).sub
      (qcSeries_tiny_baseAlt_rat .P5 (by simp [IsRatDisk]) B hne5 m0 s hs)
    |>.cast (by
      funext m
      have hdiv := h7LocQ7_divFunc_tinyDiv1_of_divXPowPS B uRef_XZ 0 pN pD (fun _ h => by omega) (fun _ h => by omega)
        (by rwa [PowerSeries.coeff_zero_eq_constantCoeff]) (by rwa [PowerSeries.coeff_zero_eq_constantCoeff])
        (fun x => (ptLaurentEmb_uRef B x).1) (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0
      have hrel : baseOffsetQ7 = Stage2.divFunc uRef_XZ - (baseAltQ7 .P1 + baseAltQ7 .P3 + baseAltQ7 .P4 + baseAltQ7 .P5) := by
        rw [divFunc_uRef_XZ]; abel
      have hd1 := disjoint_tinyDiv1_baseAltQ7 B .P1 hne1 (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0
      have hd3 := disjoint_tinyDiv1_baseAltQ7 B .P3 hB3 (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0
      have hd4 := disjoint_tinyDiv1_baseAltQ7 B .P4 hne4 (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0
      have hd5 := disjoint_tinyDiv1_baseAltQ7 B .P5 hne5 (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde) m0
      have hd13 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd1, hd3⟩)
      have hd134 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd13, hd4⟩)
      have hd1345 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd134, hd5⟩)
      rw [hrel, h7LocQ7_sub_right hdiv.1.symm hd1345, h7LocQ7_symm _ (Stage2.divFunc uRef_XZ), hdiv.2,
        h7LocQ7_add_right hd134 hd5, h7LocQ7_add_right hd13 hd4, h7LocQ7_add_right hd1 hd3]
      dsimp only [dlog, qN, qD, sTilde]; ring)

theorem qcSeries_tiny_baseOffset_c0 (B : Disk11) (m0 : ℤ_[7])
    (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    (qcSeries_tiny_baseOffset B m0 s hs).c 0 = 0 := by
  rw [QcSeries.c0_eq_eval_zero]
  have hz : (⟨tinyDiv [(B, m0 + 0 * evalPS (7 * 0) (dvd_mul_right 7 0)
      (divXPowPS 1 s (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rwa [PowerSeries.coeff_zero_eq_constantCoeff])), m0)],
      degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 := by
    apply Subtype.ext; change tinyDiv _ = 0; simp [tinyDiv]
  rw [hz, h7LocQ7_zero_left]

/-- Exact mod-`7^5` base-base pairing `h7LocQ7 (baseDiv0Q7 B) baseOffsetQ7` for ALL 11 disks `B`! -/
theorem toZModPow5_h7LocQ7_baseDiv0_baseOffset (B : Disk11) :
    PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 B) baseOffsetQ7) = h7BaseDiv0BaseOffset5 B := by
  by_cases hB0 : B = .P0
  · subst hB0
    have hP0 : Stage2.ptPlace (diskParamPt .P0 0) = Stage2.Place.inf .P0 := ptPlace_diskParamPt_inf .P0
    have hz : baseDiv0Q7 .P0 = 0 := Subtype.ext (by
      change Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1 = 0
      rw [hP0, sub_self])
    rw [hz, h7LocQ7_zero_left, map_zero]; simp [h7BaseDiv0BaseOffset5]
  · rcases toModSerN9_coords B with ⟨hx, hy, hz⟩; rcases ofList9_coords9L B with ⟨lx, ly, lz⟩
    rw [← lx] at hx; rw [← ly] at hy; rw [← lz] at hz
    rcases toModSerN9_coords .P0 with ⟨hx0, hy0, hz0⟩; rcases ofList9_coords9L .P0 with ⟨lx0, ly0, lz0⟩
    rw [← lx0] at hx0; rw [← ly0] at hy0; rw [← lz0] at hz0
    have hL1 : toModSerN 9 ((diskSpec B).xPS + (diskSpec B).yPS + (diskSpec B).zPS) =
        ofList9 (add9L (add9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2) := by simp only [map_add, hx, hy, hz, ofList9_add]
    have hL1_0 : toModSerN 9 ((diskSpec .P0).xPS + (diskSpec .P0).yPS + (diskSpec .P0).zPS) =
        ofList9 (add9L (add9L (coords9L .P0).1 (coords9L .P0).2.1) (coords9L .P0).2.2) := by simp only [map_add, hx0, hy0, hz0, ofList9_add]
    have hXZ : toModSerN 9 ((diskSpec B).xPS - (diskSpec B).zPS) = ofList9 (sub9L (coords9L B).1 (coords9L B).2.2) := by simp only [map_sub, hx, hz, ofList9_sub]
    have hXZ_0 : toModSerN 9 ((diskSpec .P0).xPS - (diskSpec .P0).zPS) = ofList9 (sub9L (coords9L .P0).1 (coords9L .P0).2.2) := by simp only [map_sub, hx0, hz0, ofList9_sub]
    have hXYZ : toModSerN 9 ((diskSpec B).xPS - (diskSpec B).yPS - (diskSpec B).zPS) =
        ofList9 (sub9L (sub9L (coords9L B).1 (coords9L B).2.1) (coords9L B).2.2) := by simp only [map_sub, hx, hy, hz, ofList9_sub]
    have hXYZ_0 : toModSerN 9 ((diskSpec .P0).xPS - (diskSpec .P0).yPS - (diskSpec .P0).zPS) =
        ofList9 (sub9L (sub9L (coords9L .P0).1 (coords9L .P0).2.1) (coords9L .P0).2.2) := by simp only [map_sub, hx0, hy0, hz0, ofList9_sub]
    have hcoeff : ∀ (p : PowerSeries ℤ_[7]) (l : List ℕ) (k : ℕ) (hk : k < 9), toModSerN 9 p = ofList9 l →
        PadicInt.toZModPow 5 (PowerSeries.coeff k p) = (l.getD k 0 : ZMod (7 ^ 5)) := fun p l k hk hp =>
      congrArg (fun s : ModSerN 9 => s.coeff ⟨k, hk⟩) hp
    have do_XYZ : (B = .P1 ∨ B = .P4 ∨ B = .P5) →
        PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 B) baseOffsetQ7) = h7BaseDiv0BaseOffset5 B := fun hB => by
      have hne2 : B ≠ .P2 := by rcases hB with rfl | rfl | rfl <;> decide
      have hne3 : B ≠ .P3 := by rcases hB with rfl | rfl | rfl <;> decide
      have hne6 : B ≠ .P6 := by rcases hB with rfl | rfl | rfl <;> decide
      have huN := toZMod_coeff0_ofList9 _ _ hXYZ (by rcases hB with rfl | rfl | rfl <;> decide +kernel)
      have huD := toZMod_coeff0_ofList9 _ _ hL1 (by rcases hB with rfl | rfl | rfl <;> decide +kernel)
      have huN0 := toZMod_coeff0_ofList9 _ _ hXYZ_0 (by decide +kernel)
      have huD0 := toZMod_coeff0_ofList9 _ _ hL1_0 (by decide +kernel)
      have hdiv := h7LocQ7_divFunc_baseDiv0Q7_of_divXPowPS B uRef_XYZ 0 0 _ _ _ _
        (fun _ h => by omega) (fun _ h => by omega) huN huD (fun _ h => by omega) (fun _ h => by omega) huN0 huD0
        (ptLaurentEmb_uRef B 0).2.1 (ptLaurentEmb_uRef .P0 0).2.1
      have hrel : baseOffsetQ7 = Stage2.divFunc uRef_XYZ - ((2 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3 + baseAltQ7 .P6) := by
        rw [divFunc_uRef_XYZ]; abel
      have hd2 := disjoint_baseDiv0Q7_baseAltQ7 B .P2 hne2 (by decide)
      have hd3 := disjoint_baseDiv0Q7_baseAltQ7 B .P3 hne3 (by decide)
      have hd6 := disjoint_baseDiv0Q7_baseAltQ7 B .P6 hne6 (by decide)
      have hd23 : Disjoint (baseDiv0Q7 B).1.support ((2 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3).1.support :=
        Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨Disjoint.mono_right (support_zsmul_subset (2 : ℤ) (baseAltQ7 .P2).1) hd2, hd3⟩)
      have hd236 : Disjoint (baseDiv0Q7 B).1.support ((2 : ℤ) • baseAltQ7 .P2 + baseAltQ7 .P3 + baseAltQ7 .P6).1.support :=
        Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd23, hd6⟩)
      rw [hrel, h7LocQ7_sub_right hdiv.1.symm hd236, h7LocQ7_symm _ (Stage2.divFunc uRef_XYZ), hdiv.2,
        h7LocQ7_add_right hd23 hd6, h7LocQ7_add_right (Disjoint.mono_right (support_zsmul_subset (2 : ℤ) (baseAltQ7 .P2).1) hd2) hd3, h7LocQ7_zsmul_right _ hd2]
      rw [map_sub, map_sub, toZModPow5_log7_div_Z7 _ _ huN huD, toZModPow5_log7_div_Z7 _ _ huN0 huD0,
        hcoeff _ _ 0 (by omega) hXYZ, hcoeff _ _ 0 (by omega) hL1,
        hcoeff _ _ 0 (by omega) hXYZ_0, hcoeff _ _ 0 (by omega) hL1_0,
        map_add, map_add, map_mul, map_intCast, Int.cast_ofNat,
        toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat .P2 (by simp [IsRatDisk]) (by decide) B hne2,
        toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat .P3 (by simp [IsRatDisk]) (by decide) B hne3,
        toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat .P6 (by simp [IsRatDisk]) (by decide) B hne6]
      rcases hB with rfl | rfl | rfl <;> (simp only [h7BaseDiv0BaseOffset5, hB0, ↓reduceIte]; ring)
    have do_XZ : (B = .P2 ∨ B = .P6 ∨ B = .V0 ∨ B = .V1 ∨ B = .V2 ∨ B = .V3) →
        PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 B) baseOffsetQ7) = h7BaseDiv0BaseOffset5 B := fun hB => by
      have hne1 : B ≠ .P1 := by rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne3 : B ≠ .P3 := by rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne4 : B ≠ .P4 := by rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne5 : B ≠ .P5 := by rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have huN := toZMod_coeff0_ofList9 _ _ hXZ (by rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
      have huD := toZMod_coeff0_ofList9 _ _ hL1 (by rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
      have huN0 := toZMod_coeff0_ofList9 _ _ hXZ_0 (by decide +kernel)
      have huD0 := toZMod_coeff0_ofList9 _ _ hL1_0 (by decide +kernel)
      have hdiv := h7LocQ7_divFunc_baseDiv0Q7_of_divXPowPS B uRef_XZ 0 0 _ _ _ _
        (fun _ h => by omega) (fun _ h => by omega) huN huD (fun _ h => by omega) (fun _ h => by omega) huN0 huD0
        (ptLaurentEmb_uRef B 0).1 (ptLaurentEmb_uRef .P0 0).1
      have hrel : baseOffsetQ7 = Stage2.divFunc uRef_XZ - (baseAltQ7 .P1 + baseAltQ7 .P3 + baseAltQ7 .P4 + baseAltQ7 .P5) := by
        rw [divFunc_uRef_XZ]; abel
      have hd1 := disjoint_baseDiv0Q7_baseAltQ7 B .P1 hne1 (by decide)
      have hd3 := disjoint_baseDiv0Q7_baseAltQ7 B .P3 hne3 (by decide)
      have hd4 := disjoint_baseDiv0Q7_baseAltQ7 B .P4 hne4 (by decide)
      have hd5 := disjoint_baseDiv0Q7_baseAltQ7 B .P5 hne5 (by decide)
      have hd13 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd1, hd3⟩)
      have hd134 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd13, hd4⟩)
      have hd1345 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd134, hd5⟩)
      rw [hrel, h7LocQ7_sub_right hdiv.1.symm hd1345, h7LocQ7_symm _ (Stage2.divFunc uRef_XZ), hdiv.2,
        h7LocQ7_add_right hd134 hd5, h7LocQ7_add_right hd13 hd4, h7LocQ7_add_right hd1 hd3]
      rw [map_sub, map_sub, toZModPow5_log7_div_Z7 _ _ huN huD, toZModPow5_log7_div_Z7 _ _ huN0 huD0,
        hcoeff _ _ 0 (by omega) hXZ, hcoeff _ _ 0 (by omega) hL1,
        hcoeff _ _ 0 (by omega) hXZ_0, hcoeff _ _ 0 (by omega) hL1_0,
        map_add, map_add, map_add,
        toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat .P1 (by simp [IsRatDisk]) (by decide) B hne1,
        toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat .P3 (by simp [IsRatDisk]) (by decide) B hne3,
        toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat .P4 (by simp [IsRatDisk]) (by decide) B hne4,
        toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat .P5 (by simp [IsRatDisk]) (by decide) B hne5]
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [h7BaseDiv0BaseOffset5, hB0, ↓reduceIte]; ring)
    cases B with
    | P0 => exact absurd rfl hB0
    | P1 => exact do_XYZ (Or.inl rfl)
    | P4 => exact do_XYZ (Or.inr (Or.inl rfl))
    | P5 => exact do_XYZ (Or.inr (Or.inr rfl))
    | P2 => exact do_XZ (Or.inl rfl)
    | P6 => exact do_XZ (Or.inr (Or.inl rfl))
    | V0 => exact do_XZ (Or.inr (Or.inr (Or.inl rfl)))
    | V1 => exact do_XZ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | V2 => exact do_XZ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | V3 => exact do_XZ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    | P3 =>
      have hZ : toModSerN 9 ((diskSpec .P3).zPS * ((diskSpec .P3).xPS + (diskSpec .P3).yPS + (diskSpec .P3).zPS)) =
          ofList9 (mul9L (coords9L .P3).2.2 (add9L (add9L (coords9L .P3).1 (coords9L .P3).2.1) (coords9L .P3).2.2)) := by
        simp only [map_mul, map_add, hx, hy, hz, ofList9_mul, ofList9_add]
      have hL02 : toModSerN 9 (((diskSpec .P3).yPS + 3 * (diskSpec .P3).zPS) ^ 2) =
          ofList9 (mul9L (add9L (coords9L .P3).2.1 (scale9L 3 (coords9L .P3).2.2)) (add9L (coords9L .P3).2.1 (scale9L 3 (coords9L .P3).2.2))) := by
        simp only [sq, map_mul, map_add, map_ofNat, hy, hz, ofList9_mul, ofList9_add, ofList9_scale, Nat.cast_ofNat]
      have hZ0 : toModSerN 9 ((diskSpec .P0).zPS * ((diskSpec .P0).xPS + (diskSpec .P0).yPS + (diskSpec .P0).zPS)) =
          ofList9 (mul9L (coords9L .P0).2.2 (add9L (add9L (coords9L .P0).1 (coords9L .P0).2.1) (coords9L .P0).2.2)) := by
        simp only [map_mul, map_add, hx0, hy0, hz0, ofList9_mul, ofList9_add]
      have hL02_0 : toModSerN 9 (((diskSpec .P0).yPS + 3 * (diskSpec .P0).zPS) ^ 2) =
          ofList9 (mul9L (add9L (coords9L .P0).2.1 (scale9L 3 (coords9L .P0).2.2)) (add9L (coords9L .P0).2.1 (scale9L 3 (coords9L .P0).2.2))) := by
        simp only [sq, map_mul, map_add, map_ofNat, hy0, hz0, ofList9_mul, ofList9_add, ofList9_scale, Nat.cast_ofNat]
      have huN := toZMod_coeff0_ofList9 _ _ hZ (by decide +kernel)
      have huD := toZMod_coeff0_ofList9 _ _ hL02 (by decide +kernel)
      have huN0 : PadicInt.toZMod (PowerSeries.coeff 2 ((diskSpec .P0).zPS * ((diskSpec .P0).xPS + (diskSpec .P0).yPS + (diskSpec .P0).zPS))) ≠ 0 := by
        rw [← toZMod_comp_toZModPow 5 (by omega), hcoeff _ _ 2 (by omega) hZ0]; decide +kernel
      have huD0 : PadicInt.toZMod (PowerSeries.coeff 2 (((diskSpec .P0).yPS + 3 * (diskSpec .P0).zPS) ^ 2)) ≠ 0 := by
        rw [← toZMod_comp_toZModPow 5 (by omega), hcoeff _ _ 2 (by omega) hL02_0]; decide +kernel
      have hN0_lt : ∀ j < 2, PowerSeries.coeff j ((diskSpec .P0).zPS * ((diskSpec .P0).xPS + (diskSpec .P0).yPS + (diskSpec .P0).zPS)) = 0 := by
        rcases dvd_mul_of_dvd_left wAlt_van_facts.1 ((diskSpec .P0).xPS + (diskSpec .P0).yPS + (diskSpec .P0).zPS) with ⟨g, hg⟩
        intro j hj; rw [hg, PowerSeries.coeff_X_pow_mul']; simp [show ¬ (2 ≤ j) by omega]
      have hD0_lt : ∀ j < 2, PowerSeries.coeff j (((diskSpec .P0).yPS + 3 * (diskSpec .P0).zPS) ^ 2) = 0 := by
        have hD2 : PowerSeries.X ^ 2 ∣ ((diskSpec .P0).yPS + 3 * (diskSpec .P0).zPS) ^ 2 := by
          have := pow_dvd_pow_of_dvd wAlt_van_facts.2.1 2
          rwa [← pow_mul] at this
        rcases hD2 with ⟨g, hg⟩
        intro j hj; rw [hg, PowerSeries.coeff_X_pow_mul']; simp [show ¬ (2 ≤ j) by omega]
      have hdiv := h7LocQ7_divFunc_baseDiv0Q7_of_divXPowPS .P3 uRef_Z 0 2 _ _ _ _
        (fun _ h => by omega) (fun _ h => by omega) huN huD hN0_lt hD0_lt huN0 huD0
        (ptLaurentEmb_uRef .P3 0).2.2 (ptLaurentEmb_uRef .P0 0).2.2
      have hrel : baseOffsetQ7 = Stage2.divFunc uRef_Z - (baseAltQ7 .P1 + baseAltQ7 .P2) := by rw [divFunc_uRef_Z]; abel
      have hd1 := disjoint_baseDiv0Q7_baseAltQ7 .P3 .P1 (by decide) (by decide)
      have hd2 := disjoint_baseDiv0Q7_baseAltQ7 .P3 .P2 (by decide) (by decide)
      have hd12 := Disjoint.mono_right Finsupp.support_add (Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩)
      rw [hrel, h7LocQ7_sub_right hdiv.1.symm hd12, h7LocQ7_symm _ (Stage2.divFunc uRef_Z), hdiv.2, h7LocQ7_add_right hd1 hd2]
      rw [map_sub, map_sub, toZModPow5_log7_div_Z7 _ _ huN huD, toZModPow5_log7_div_Z7 _ _ huN0 huD0,
        hcoeff _ _ 0 (by omega) hZ, hcoeff _ _ 0 (by omega) hL02,
        hcoeff _ _ 2 (by omega) hZ0, hcoeff _ _ 2 (by omega) hL02_0, map_add,
        toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat .P1 (by simp [IsRatDisk]) (by decide) .P3 (by decide),
        toZModPow5_h7LocQ7_baseDiv0_baseAlt_rat .P2 (by simp [IsRatDisk]) (by decide) .P3 (by decide)]
      simp only [h7BaseDiv0BaseOffset5, show Disk11.P3 ≠ Disk11.P0 by decide, ↓reduceIte]; ring

end BdmtvSplitCartan13.Stage4

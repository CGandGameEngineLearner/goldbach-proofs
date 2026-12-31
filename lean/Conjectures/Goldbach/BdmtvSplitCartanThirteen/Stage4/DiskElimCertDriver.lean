import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimBridge3

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Shared Zero-Coupling Certificate Driver

Zero-coupling certificate driver (ZERO imports from `AwayInter*`) shared by all 11 disk
elimination certificates (`DiskElimCertsVacant`, `DiskElimCertsOcc1`, `DiskElimCertsOcc2`):
1. Zero-coupling `qcH1`, `qcH2`, `Eclean1Q7`, `Eclean2Q7`, `tanResDivQ7`, and `ptDiv0Q7` pairings.
2. Universal `T2` and `T3` Chow polynomial bridges (`t2PwPS/QvPS`, `t3PwPS/QvPS`, `t2/t3_chow_poly_spec`).
3. Universal `ModSer5` certifiers (`toModSer5_invUnitPS_of_mul`, `toModSer5_solveMatPS_of_mulVec`,
   `toModSer5_shiftPS_eq`, `toModSer5_henselRootPSFrom_eq`, `mod5To4_henselRoot_eq`,
   `mod5To4_eq_of_evalModSer5AtSevenMul_eq`, `toZModPow5_log7_evalPS_unit_div`).
4. Fast `mod5To49` / `mod5To343` factoring lemmas (so `decide +kernel` runs over 49 or 343 elements
   in milliseconds instead of 16,807).
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Classical Matrix Polynomial

/-! ## Section 1: Zero-Coupling `qcH1` / `qcH2` & `ptDiv0Q7` Pairing Lemmas -/

/-- Degree-0 divisor `[Q(m)] - [P0]` over `ℚ_[7]`. -/
noncomputable def ptDiv0Q7 (Q : Disk11) (m : ℤ_[7]) : Stage2.Div0 ℚ_[7] :=
  ⟨Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1, by
    change Stage2.degDiv _ = 0
    rw [map_sub, Stage2.degDiv_single, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
    simp [Stage2.placeDeg]⟩

lemma ptDiv0Q7_eq_base_add_tiny (Q : Disk11) (m : ℤ_[7]) :
    ptDiv0Q7 Q m = baseDiv0Q7 Q + ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ := by
  apply Subtype.ext
  change Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) (1 : ℤ) - Finsupp.single (Stage2.Place.inf .P0) 1 =
    (Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) +
    (Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 - Finsupp.single (Stage2.ptPlace (diskParamPt Q 0)) 1 + 0)
  abel

/-- Nonvanishing of `tanLineCoordsV1` at every point `diskParam Q m` on all 11 disks. -/
theorem tanLineCoordsV1_ne_zero (Q : Disk11) (m : ℤ_[7]) :
    Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
      (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2) ≠ 0 := by
  intro h0
  let p := diskParam Q m
  have hzero : ∀ a b c : ℤ_[7],
      Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.linFormV1 a b c) = 0 →
      PadicInt.toZMod a = 0 ∧ PadicInt.toZMod b = 0 ∧ PadicInt.toZMod c = 0 := by
    intro a b c h
    have hmap : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.linFormV1 a b c) =
        Stage2.linFormV1 (a : ℚ_[7]) (b : ℚ_[7]) (c : ℚ_[7]) := by
      funext t; simp [Stage2.mapV, Stage2.linFormV1, Stage2.monToV]
    rw [hmap] at h
    have ha0 := Stage2.evalV_linFormV1 (a : ℚ_[7]) (b : ℚ_[7]) (c : ℚ_[7]) 1 0 0 (by unfold qfPoly; ring)
    have hb0 := Stage2.evalV_linFormV1 (a : ℚ_[7]) (b : ℚ_[7]) (c : ℚ_[7]) 0 1 0 (by unfold qfPoly; ring)
    have hac0 := Stage2.evalV_linFormV1 (a : ℚ_[7]) (b : ℚ_[7]) (c : ℚ_[7]) 1 0 1 (by unfold qfPoly; ring)
    rw [h, Stage2.evalV_zero] at ha0 hb0 hac0
    have ha : (a : ℚ_[7]) = 0 := by linear_combination -ha0
    have hb : (b : ℚ_[7]) = 0 := by linear_combination -hb0
    have hc : (c : ℚ_[7]) = 0 := by linear_combination -hac0 + ha0
    exact ⟨by rw [PadicInt.coe_eq_zero.mp ha, map_zero],
           by rw [PadicInt.coe_eq_zero.mp hb, map_zero],
           by rw [PadicInt.coe_eq_zero.mp hc, map_zero]⟩
  rcases hzero _ _ _ h0 with ⟨hdx, hdy, hdz⟩
  have hrx : PadicInt.toZMod p.1 = (diskMod7Coords Q).1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).xPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.1,
      (toZMod_diskSpec_coords Q).1]
  have hry : PadicInt.toZMod p.2.1 = (diskMod7Coords Q).2.1 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).yPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.1,
      (toZMod_diskSpec_coords Q).2.1]
  have hrz : PadicInt.toZMod p.2.2 = (diskMod7Coords Q).2.2 := by
    change PadicInt.toZMod (evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q).zPS) = _
    rw [toZMod_evalPS, ← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec Q).coeff0_coords.2.2,
      (toZMod_diskSpec_coords Q).2.2]
  have hdx0 : qfDx (diskMod7Coords Q).1 (diskMod7Coords Q).2.1 (diskMod7Coords Q).2.2 = 0 := by
    rw [← hrx, ← hry, ← hrz]
    simpa only [qfDx, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg] using hdx
  have hdy0 : qfDy (diskMod7Coords Q).1 (diskMod7Coords Q).2.1 (diskMod7Coords Q).2.2 = 0 := by
    rw [← hrx, ← hry, ← hrz]
    simpa only [qfDy, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg] using hdy
  have hdz0 : qfDz (diskMod7Coords Q).1 (diskMod7Coords Q).2.1 (diskMod7Coords Q).2.2 = 0 := by
    rw [← hrx, ← hry, ← hrz]
    simpa only [qfDz, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg] using hdz
  cases Q <;>
    first | exact absurd hdx0 (by decide) | exact absurd hdy0 (by decide) | exact absurd hdz0 (by decide)

/-- Tangent residual divisor `tanRes(Q(m)) = divHom 1 (L_tan(Q(m))) - 2 • [Q(m)]` over `ℚ_[7]`. -/
noncomputable def tanResDivQ7 (Q : Disk11) (m : ℤ_[7]) : Stage2.Div ℚ_[7] :=
  Stage2.divHom 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7])
    (tanLineCoordsV1 (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2))
    (tanLineCoordsV1_ne_zero Q m) -
  (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1

lemma degDiv_tanResDivQ7 (Q : Disk11) (m : ℤ_[7]) : Stage2.degDiv (tanResDivQ7 Q m) = 2 := by
  simp only [tanResDivQ7, map_sub, map_zsmul, Stage2.degDiv_divHom, Stage2.degDiv_single,
    Stage2.placeDeg_ptPlace]; norm_num

/-- Zero-coupling `Eclean1` divisor over `ℚ_[7]`. -/
noncomputable def Eclean1Q7 (Q : Disk11) (m : ℤ_[7]) (T2_div : Stage2.Div ℚ_[7])
    (hT2 : Stage2.degDiv T2_div = 3) : Stage2.Div0 ℚ_[7] :=
  ⟨(3 : ℤ) • T2_div - tanResDivQ7 Q m +
    (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
    (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 -
    (13 : ℤ) • D0_altQ7, by
    change Stage2.degDiv _ = 0
    simp only [map_sub, map_add, map_zsmul, hT2, degDiv_tanResDivQ7, degDiv_D0_altQ7,
      Stage2.degDiv_single, Stage2.placeDeg_ptPlace]; norm_num⟩

/-- Zero-coupling `Eclean2` divisor over `ℚ_[7]`. -/
noncomputable def Eclean2Q7 (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : Stage2.degDiv T2_div = 3) (hT3 : Stage2.degDiv T3_div = 4) : Stage2.Div0 ℚ_[7] :=
  ⟨T3_div - T2_div -
    Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
    (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 -
    (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1, by
    change Stage2.degDiv _ = 0
    simp only [map_sub, map_add, map_zsmul, hT2, hT3, Stage2.degDiv_single,
      Stage2.placeDeg_ptPlace]; norm_num⟩

/-- Zero-coupling primitive `ψ₁` and `ψ₂` values at `diskParam Q m`. -/
noncomputable def qcPsi1Q7 (Q : Disk11) (m : ℤ_[7]) : ℚ_[7] :=
  let p := diskParam Q m
  ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])

noncomputable def qcPsi2Q7 (Q : Disk11) (m : ℤ_[7]) : ℚ_[7] :=
  let p := diskParam Q m
  ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])

/-- Zero-coupling Quadratic Chabauty functions `qcH1` and `qcH2` on disk `Q` at parameter `m`. -/
noncomputable def qcH1 (Q : Disk11) (m : ℤ_[7]) (T2_div : Stage2.Div ℚ_[7])
    (hT2 : Stage2.degDiv T2_div = 3) : ℤ_[7] :=
  -h7LocQ7 (ptDiv0Q7 Q m) (Eclean1Q7 Q m T2_div hT2) +
  log7 (qcPsi1Q7 Q m) -
  trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q m)))

noncomputable def qcH2 (Q : Disk11) (m : ℤ_[7]) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : Stage2.degDiv T2_div = 3) (hT3 : Stage2.degDiv T3_div = 4) : ℤ_[7] :=
  -h7LocQ7 (ptDiv0Q7 Q m) (Eclean2Q7 T2_div T3_div hT2 hT3) +
  log7 (qcPsi2Q7 Q m) -
  trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q m)))

/-! ### Disjointness & Mod-`7^5` Pairing Lemmas for `ptDiv0Q7 Q m` -/

lemma mem_support_ptDiv0Q7 {Q : Disk11} {m : ℤ_[7]} {v : Stage2.Place ℚ_[7]}
    (hv : v ∈ (ptDiv0Q7 Q m).1.support) :
    v = Stage2.ptPlace (diskParamPt Q m) ∨ v = Stage2.ptPlace (diskParamPt .P0 0) := by
  rcases Finset.mem_union.mp (Finsupp.support_sub hv) with a | b
  · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
  · rw [← ptPlace_diskParamPt_inf .P0] at b
    exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))

lemma disjoint_ptDiv0Q7_WBasisQ7 (Q : Disk11) (m : ℤ_[7]) (k : Fin 3) :
    Disjoint (ptDiv0Q7 Q m).1.support (WBasisQ7 k).1.support := by
  rw [Finset.disjoint_left]; intro v hv1 hv2
  have h1 := mem_support_ptDiv0Q7 hv1
  rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with h2 | h2
  · rcases h1 with rfl | rfl <;> exact ptPlace_notMem_RLineQ7 _ _ 0 h2
  · rcases h1 with rfl | rfl <;> exact ptPlace_notMem_RLineQ7 _ _ k.succ h2

lemma toZModPow5_h7LocQ7_ptDiv0_WBasis (Q : Disk11) (m : ℤ_[7]) (k : Fin 3) :
    PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 Q m) (WBasisQ7 k)) =
      baseHeightW5 Q k + h7TinyW5 k Q (PadicInt.toZModPow 5 m) := by
  rw [ptDiv0Q7_eq_base_add_tiny,
    h7LocQ7_add_left (disjoint_baseDiv0Q7_WBasisQ7 Q k) (disjoint_tinyDiv1_WBasisQ7 Q m k),
    map_add, toZModPow5_h7LocQ7_base_WBasis, toZModPow5_h7LocQ7_tiny_WBasis]

lemma disjoint_ptDiv0Q7_baseOffsetQ7 (Q : Disk11) (m : ℤ_[7]) :
    Disjoint (ptDiv0Q7 Q m).1.support baseOffsetQ7.1.support := by
  rw [ptDiv0Q7_eq_base_add_tiny]
  exact Disjoint.mono_left Finsupp.support_add
    (Finset.disjoint_union_left.mpr ⟨disjoint_baseDiv0Q7_baseOffsetQ7 Q, disjoint_tinyDiv1_baseOffsetQ7 Q m 0⟩)

lemma toZModPow5_h7LocQ7_ptDiv0_baseOffset (Q : Disk11) (m : ℤ_[7]) :
    PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 Q m) baseOffsetQ7) =
      h7BaseDiv0BaseOffset5 Q + h7TinyBaseOffset5 Q (PadicInt.toZModPow 5 m) := by
  rw [ptDiv0Q7_eq_base_add_tiny,
    h7LocQ7_add_left (disjoint_baseDiv0Q7_baseOffsetQ7 Q) (disjoint_tinyDiv1_baseOffsetQ7 Q m 0),
    map_add, toZModPow5_h7LocQ7_baseDiv0_baseOffset, toZModPow5_h7LocQ7_tiny_baseOffset,
    map_zero, h7TinyBaseOffset5_zero, sub_zero]

lemma disjoint_ptDiv0Q7_baseAltQ7 (Q B : Disk11) (hQB : Q ≠ B) (hB0 : B ≠ .P0) (m : ℤ_[7]) :
    Disjoint (ptDiv0Q7 Q m).1.support (baseAltQ7 B).1.support := by
  rw [ptDiv0Q7_eq_base_add_tiny]
  exact Disjoint.mono_left Finsupp.support_add
    (Finset.disjoint_union_left.mpr ⟨disjoint_baseDiv0Q7_baseAltQ7 Q B hQB hB0, disjoint_tinyDiv1_baseAltQ7 Q B hQB m 0⟩)

lemma toZModPow5_h7LocQ7_ptDiv0_baseAlt (Q B : Disk11) (hQB : Q ≠ B) (hB0 : B ≠ .P0) (m : ℤ_[7]) :
    PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 Q m) (baseAltQ7 B)) =
      h7BaseDiv0BaseAlt5 B Q + h7TinyBaseAlt5 B Q (PadicInt.toZModPow 5 m) := by
  rw [ptDiv0Q7_eq_base_add_tiny,
    h7LocQ7_add_left (disjoint_baseDiv0Q7_baseAltQ7 Q B hQB hB0) (disjoint_tinyDiv1_baseAltQ7 Q B hQB m 0),
    map_add, toZModPow5_h7LocQ7_baseDiv0_baseAlt B Q hB0 hQB,
    toZModPow5_h7LocQ7_tiny_baseAlt B Q hQB m 0, map_zero, h7TinyBaseAlt5_zero, sub_zero]

lemma disjoint_ptDiv0Q7_tinyDiv1 (Q B : Disk11) (hBQ : B ≠ Q) (hB0 : B ≠ .P0) (m mB : ℤ_[7]) :
    Disjoint (ptDiv0Q7 Q m).1.support (tinyDiv [(B, mB, 0)]).support := by
  rw [Finset.disjoint_left]; intro v hv1 hv2
  have h1 := mem_support_ptDiv0Q7 hv1
  simp only [tinyDiv, add_zero] at hv2
  have h2 : v = Stage2.ptPlace (diskParamPt B mB) ∨ v = Stage2.ptPlace (diskParamPt B 0) := by
    rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with a | b
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
    · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
  rcases h1 with rfl | rfl <;> rcases h2 with he | he <;>
    first | exact hBQ (ptPlace_diskParamPt_inj he).1.symm | exact hB0 (ptPlace_diskParamPt_inj he).1.symm

lemma toZModPow5_h7LocQ7_ptDiv0_tinyDiv1 (Q B : Disk11) (hBQ : B ≠ Q) (hB0 : B ≠ .P0) (m mB : ℤ_[7]) :
    PadicInt.toZModPow 5 (h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B, mB, 0)], degDiv_tinyDiv _⟩) =
      h7TinyBaseAlt5 Q B (PadicInt.toZModPow 5 mB) - h7TinyBaseAlt5 .P0 B (PadicInt.toZModPow 5 mB) +
      ModBiv4.evalDoubleInt5 (bidiffMod4 Q B) (PadicInt.toZModPow 5 m) 0 (PadicInt.toZModPow 5 mB) 0 := by
  have hd_base : Disjoint (baseDiv0Q7 Q).1.support (tinyDiv [(B, mB, 0)]).support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have h1 : v = Stage2.ptPlace (diskParamPt Q 0) ∨ v = Stage2.ptPlace (diskParamPt .P0 0) := by
      rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with a | b
      · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
      · rw [← ptPlace_diskParamPt_inf .P0] at b
        exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
    simp only [tinyDiv, add_zero] at hv2
    have h2 : v = Stage2.ptPlace (diskParamPt B mB) ∨ v = Stage2.ptPlace (diskParamPt B 0) := by
      rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with a | b
      · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
      · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
    rcases h1 with rfl | rfl <;> rcases h2 with he | he <;>
      first | exact hBQ (ptPlace_diskParamPt_inj he).1.symm | exact hB0 (ptPlace_diskParamPt_inj he).1.symm
  have hd_tiny : Disjoint (tinyDiv [(Q, m, 0)]).support (tinyDiv [(B, mB, 0)]).support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [tinyDiv, add_zero] at hv1 hv2
    have h1 : v = Stage2.ptPlace (diskParamPt Q m) ∨ v = Stage2.ptPlace (diskParamPt Q 0) := by
      rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with a | b
      · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
      · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
    have h2 : v = Stage2.ptPlace (diskParamPt B mB) ∨ v = Stage2.ptPlace (diskParamPt B 0) := by
      rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with a | b
      · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
      · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
    rcases h1 with rfl | rfl <;> rcases h2 with he | he <;> exact hBQ (ptPlace_diskParamPt_inj he).1.symm
  have hbase_diff : baseDiv0Q7 Q = baseAltQ7 Q - baseAltQ7 .P0 := by
    have h := baseAltQ7_sub_baseDiv0Q7 Q; rw [divFunc_uL0DivL1_eq] at h
    exact eq_sub_of_add_eq (by rw [← h]; abel)
  rw [ptDiv0Q7_eq_base_add_tiny, h7LocQ7_add_left hd_base hd_tiny, map_add]
  congr 1
  · rw [h7LocQ7_symm, hbase_diff,
      h7LocQ7_sub_right (disjoint_tinyDiv1_baseAltQ7 B Q hBQ mB 0) (disjoint_tinyDiv1_baseAltQ7 B .P0 hB0 mB 0),
      map_sub, toZModPow5_h7LocQ7_tiny_baseAlt Q B hBQ mB 0,
      toZModPow5_h7LocQ7_tiny_baseAlt .P0 B hB0 mB 0, map_zero,
      h7TinyBaseAlt5_zero, h7TinyBaseAlt5_zero, sub_zero, sub_zero]
  · rw [h7LocQ7_tiny_disk Q m 0 B hBQ mB 0, pairThirdKindAll_eq_doubleIntBidiff,
      toZModPow5_doubleIntBidiff, toModBiv4_bidiffBivPS_all, map_zero]

/-- Universal `h7LocQ7 (ptDiv0Q7 Q m) (divFunc u)` when `ordAt (Q(m)) u = 0`, `ordAt (P0) u = 0`. -/
lemma h7LocQ7_ptDiv0_divFunc_of_normRes (Q : Disk11) (m : ℤ_[7]) (u : (Stage2.QfFuncField ℚ_[7])ˣ)
    (hordQ : Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u = 0)
    (hord0 : Stage2.ordAt (Stage2.Place.inf .P0) u = 0) :
    Disjoint (Stage2.divFuncRaw u).support (ptDiv0Q7 Q m).1.support ∧
    h7LocQ7 (ptDiv0Q7 Q m) (Stage2.divFunc u) =
      log7 (Stage2.normRes (Stage2.ptPlace (diskParamPt Q m)) u.val /
            Stage2.normRes (Stage2.Place.inf .P0) u.val) := by
  have hdisj : Disjoint (Stage2.divFuncRaw u).support (ptDiv0Q7 Q m).1.support := by
    rw [Finset.disjoint_right]; intro v hv hmem
    rw [Finsupp.mem_support_iff, Stage2.divFuncRaw_apply] at hmem
    rcases Finset.mem_union.mp (Finsupp.support_sub hv) with a | b
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset a)] at hmem; exact hmem hordQ
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset b)] at hmem; exact hmem hord0
  refine ⟨hdisj, ?_⟩
  rw [h7LocQ7_symm, h7LocQ7_divFunc u (ptDiv0Q7 Q m) hdisj]
  have h1 : ∀ v ∈ (Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) (1 : ℤ)).support, Stage2.ordAt v u = 0 :=
    fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact hordQ
  have h2 : ∀ v ∈ (Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ)).support, Stage2.ordAt v u = 0 :=
    fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact hord0
  have h2n : ∀ v ∈ (-(Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ))).support, Stage2.ordAt v u = 0 :=
    fun v hv => h2 v (by rwa [Finsupp.support_neg] at hv)
  change log7 (Stage2.evalDiv u (Finsupp.single (Stage2.ptPlace (diskParamPt Q m)) 1 -
    Finsupp.single (Stage2.Place.inf .P0) 1)) = _
  rw [sub_eq_add_neg, Stage2.evalDiv_add u h1 h2n,
    show -(Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ)) =
      (-1 : ℤ) • Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ) by simp,
    Stage2.evalDiv_zsmul u (-1) h2, Stage2.evalDiv_single, Stage2.evalDiv_single,
    zpow_one, zpow_one, zpow_neg_one, ← div_eq_mul_inv]

/-- Universal unit-evaluation `h7LocQ7 (ptDiv0Q7 Q m) (divFunc (A / B))` formula. -/
lemma h7LocQ7_ptDiv0_divHomRatio_unit {d : ℕ} (Q : Disk11) (m : ℤ_[7])
    (A B : Stage2.V d ℚ_[7]) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAQ : Stage2.evalV d A (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0)
    (hBQ : Stage2.evalV d B (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 ≠ 0)
    (hA0 : Stage2.evalV d A 1 0 0 ≠ 0) (hB0 : Stage2.evalV d B 1 0 0 ≠ 0) :
    let u := Stage2.toFuncFieldUnit d A hA / Stage2.toFuncFieldUnit d B hB
    Disjoint (Stage2.divFuncRaw u).support (ptDiv0Q7 Q m).1.support ∧
    h7LocQ7 (ptDiv0Q7 Q m) (Stage2.divFunc u) =
      log7 ((Stage2.evalV d A (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 /
             Stage2.evalV d B (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2) /
            (Stage2.evalV d A 1 0 0 / Stage2.evalV d B 1 0 0)) := by
  intro u
  have hQ0 : qfPoly (1 : ℚ_[7]) 0 0 = 0 := by unfold qfPoly; ring
  have hne0 : (1 : ℚ_[7]) ≠ 0 ∨ (0 : ℚ_[7]) ≠ 0 ∨ (0 : ℚ_[7]) ≠ 0 := Or.inl one_ne_zero
  have hP0_eq : Stage2.Place.inf .P0 = Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0) := by
    rw [← Stage2.ptPlace_P0]; rfl
  have hordQ : Stage2.ordAt (Stage2.ptPlace (diskParamPt Q m)) u = 0 := by
    have hdiv := Stage2.divHomRatio_val d A B hA hB
    have hpl := congrFun (congrArg DFunLike.coe hdiv) (Stage2.ptPlace (diskParamPt Q m))
    change Stage2.ordAt _ u = _ at hpl
    have h0A : Stage2.divHom d A hA (Stage2.ptPlace (diskParamPt Q m)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff d A hA _ _ _
        (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)).not.mpr hAQ)) (Stage2.divHom_nonneg d A hA _)
    have h0B : Stage2.divHom d B hB (Stage2.ptPlace (diskParamPt Q m)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff d B hB _ _ _
        (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m)).not.mpr hBQ)) (Stage2.divHom_nonneg d B hB _)
    rw [hpl, Finsupp.sub_apply, h0A, h0B, sub_self]
  have hord0 : Stage2.ordAt (Stage2.Place.inf .P0) u = 0 := by
    rw [hP0_eq]
    have hdiv := Stage2.divHomRatio_val d A B hA hB
    have hpl := congrFun (congrArg DFunLike.coe hdiv) (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0))
    change Stage2.ordAt _ u = _ at hpl
    have h0A : Stage2.divHom d A hA (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff d A hA 1 0 0 hne0 hQ0).not.mpr hA0))
        (Stage2.divHom_nonneg d A hA _)
    have h0B : Stage2.divHom d B hB (Stage2.ptPlace (Stage2.mkPt (1 : ℚ_[7]) 0 0 hne0 hQ0)) = 0 :=
      le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff d B hB 1 0 0 hne0 hQ0).not.mpr hB0))
        (Stage2.divHom_nonneg d B hB _)
    rw [hpl, Finsupp.sub_apply, h0A, h0B, sub_self]
  rcases h7LocQ7_ptDiv0_divFunc_of_normRes Q m u hordQ hord0 with ⟨hdisj, hval⟩
  refine ⟨hdisj, ?_⟩
  have hu_val : u.val = Stage2.toFuncField d A / Stage2.toFuncField d B := by
    simp [u, Stage2.toFuncFieldUnit]
  have hnrQ : Stage2.normRes (Stage2.ptPlace (diskParamPt Q m)) (Stage2.toFuncField d A / Stage2.toFuncField d B) =
      Stage2.evalV d A (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 /
      Stage2.evalV d B (diskParam Q m).1 (diskParam Q m).2.1 (diskParam Q m).2.2 := by
    unfold diskParamPt
    exact Stage2.normRes_ptPlace_divHomRatio A B (diskParam_coe_ne Q m) (diskParam_coe_qfPoly Q m) hBQ
  rw [hval, hu_val, hnrQ, hP0_eq, Stage2.normRes_ptPlace_divHomRatio A B hne0 hQ0 hB0]

/-! ## Section 2: Universal `T2` and `T3` Chow Polynomials & `PowerSeries ℤ_[7]` `Pw / Qv` -/

lemma map_qcEvalDeg5_fn {R S : Type*} [CommRing R] [CommRing S] (f : R → S)
    (h0 : f 0 = 0) (hadd : ∀ a b, f (a + b) = f a + f b) (hmul : ∀ a b, f (a * b) = f a * f b)
    (h1 : f 1 = 1) (hint : ∀ n : ℤ, f (n : R) = (n : S))
    (v : Fin 18 → ℤ) (x y z : R) :
    f (qcEvalDeg5 v x y z) = qcEvalDeg5 v (f x) (f y) (f z) := by
  have hsum : ∀ (I : Finset (Fin 18)) (g : Fin 18 → R), f (∑ i ∈ I, g i) = ∑ i ∈ I, f (g i) := fun I g => by
    induction I using Finset.induction_on with
    | empty => simpa using h0
    | insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  have hpow : ∀ (a : R) (k : ℕ), f (a ^ k) = (f a) ^ k := fun a k => by
    induction k with
    | zero => simpa using h1
    | succ r ih => rw [pow_succ, pow_succ, hmul, ih]
  unfold qcEvalDeg5
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmul, hint]
  congr 1
  fin_cases i <;> simp [qcMon5Val, hmul, hpow]

lemma t2DenW_toZMod_ne_zero (Q : Disk11) :
    PadicInt.toZMod (PowerSeries.constantCoeff
      (t2DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) ≠ 0 := by
  have hx0 : PowerSeries.constantCoeff (diskSpec Q).xPS = (diskSpec Q).x0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact (diskSpec Q).coeff0_coords.1
  have hy0 : PowerSeries.constantCoeff (diskSpec Q).yPS = (diskSpec Q).y0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact (diskSpec Q).coeff0_coords.2.1
  have hz0 : PowerSeries.constantCoeff (diskSpec Q).zPS = (diskSpec Q).z0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact (diskSpec Q).coeff0_coords.2.2
  have hmap : PadicInt.toZMod (PowerSeries.constantCoeff
      (t2DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) =
      t2DenW (diskMod7Coords Q).1 (diskMod7Coords Q).2.1 (diskMod7Coords Q).2.2 := by
    simp only [t2DenW, map_add, map_sub, map_mul, map_pow, map_ofNat, hx0, hy0, hz0,
      (toZMod_diskSpec_coords Q).1, (toZMod_diskSpec_coords Q).2.1, (toZMod_diskSpec_coords Q).2.2]
  rw [hmap]
  cases Q <;> decide

lemma t3DenW_toZMod_ne_zero (Q : Disk11) :
    PadicInt.toZMod (PowerSeries.constantCoeff
      (qcT3DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) ≠ 0 := by
  have hx0 : PowerSeries.constantCoeff (diskSpec Q).xPS = (diskSpec Q).x0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact (diskSpec Q).coeff0_coords.1
  have hy0 : PowerSeries.constantCoeff (diskSpec Q).yPS = (diskSpec Q).y0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact (diskSpec Q).coeff0_coords.2.1
  have hz0 : PowerSeries.constantCoeff (diskSpec Q).zPS = (diskSpec Q).z0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact (diskSpec Q).coeff0_coords.2.2
  have hmap : PadicInt.toZMod (PowerSeries.constantCoeff
      (qcT3DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) =
      qcT3DenW (diskMod7Coords Q).1 (diskMod7Coords Q).2.1 (diskMod7Coords Q).2.2 := by
    unfold qcT3DenW
    rw [map_qcEvalDeg5_fn (PowerSeries.constantCoeff (R := ℤ_[7])) (map_zero _) (map_add _)
          (map_mul _) (map_one _) (fun n => by simp),
        map_qcEvalDeg5_fn PadicInt.toZMod (map_zero _) (map_add _)
          (map_mul _) (map_one _) (map_intCast _),
        hx0, hy0, hz0, (toZMod_diskSpec_coords Q).1, (toZMod_diskSpec_coords Q).2.1,
        (toZMod_diskSpec_coords Q).2.2]
  rw [hmap]
  cases Q <;> decide +kernel

/-- Exact `PowerSeries ℤ_[7]` monic cubic `t2PwPS` and linear `ε`-coeff `t2QvPS` for `T₂` on disk `Q`. -/
noncomputable def t2PwPS (Q : Disk11) (lam : ℤ) : Fin 3 → PowerSeries ℤ_[7] :=
  let x := (diskSpec Q).xPS; let y := (diskSpec Q).yPS; let z := (diskSpec Q).zPS
  let invD := invUnitPS (t2DenW x y z) (t2DenW_toZMod_ne_zero Q)
  let L := PowerSeries.C (lam : ℤ_[7])
  ![-(t2E3yw x y z + L * qcT2M12w x y z + L ^ 2 * qcT2M21w x y z + L ^ 3 * t2E3w x y z) * invD,
    (t2E2yw x y z + L * qcT2M11w x y z + L ^ 2 * t2E2w x y z) * invD,
    -(t2E1yw x y z + L * t2E1w x y z) * invD]

noncomputable def t2QvPS (Q : Disk11) (lam : ℤ) : Fin 3 → PowerSeries ℤ_[7] :=
  let x := (diskSpec Q).xPS; let y := (diskSpec Q).yPS; let z := (diskSpec Q).zPS
  let invD := invUnitPS (t2DenW x y z) (t2DenW_toZMod_ne_zero Q)
  let L := PowerSeries.C (lam : ℤ_[7])
  ![(qcT2M12w x y z + 2 * L * qcT2M21w x y z + 3 * L ^ 2 * t2E3w x y z) * invD,
    -(qcT2M11w x y z + 2 * L * t2E2w x y z) * invD,
    t2E1w x y z * invD]

/-- Exact `PowerSeries ℤ_[7]` monic quartic `t3PwPS` and linear `ε`-coeff `t3QvPS` for `T₃` on disk `Q`. -/
noncomputable def t3PwPS (Q : Disk11) (lam : ℤ) : Fin 4 → PowerSeries ℤ_[7] :=
  let x := (diskSpec Q).xPS; let y := (diskSpec Q).yPS; let z := (diskSpec Q).zPS
  let invD := invUnitPS (qcT3DenW x y z) (t3DenW_toZMod_ne_zero Q)
  let g : Fin 15 → PowerSeries ℤ_[7] := fun k => qcEvalDeg5 (qcT3CwVec k) x y z * invD
  let L := PowerSeries.C (lam : ℤ_[7])
  ![g 14 + L * g 13 + L ^ 2 * g 11 + L ^ 3 * g 8 + L ^ 4 * g 4,
    -(g 12 + L * g 10 + L ^ 2 * g 7 + L ^ 3 * g 3),
    g 9 + L * g 6 + L ^ 2 * g 2,
    -(g 5 + L * g 1)]

noncomputable def t3QvPS (Q : Disk11) (lam : ℤ) : Fin 4 → PowerSeries ℤ_[7] :=
  let x := (diskSpec Q).xPS; let y := (diskSpec Q).yPS; let z := (diskSpec Q).zPS
  let invD := invUnitPS (qcT3DenW x y z) (t3DenW_toZMod_ne_zero Q)
  let g : Fin 15 → PowerSeries ℤ_[7] := fun k => qcEvalDeg5 (qcT3CwVec k) x y z * invD
  let L := PowerSeries.C (lam : ℤ_[7])
  ![-(g 13 + 2 * L * g 11 + 3 * L ^ 2 * g 8 + 4 * L ^ 3 * g 4),
    g 10 + 2 * L * g 7 + 3 * L ^ 2 * g 3,
    -(g 6 + 2 * L * g 2),
    g 1]

/-- Universal `T₂` Chow-polynomial bridge (`hchow_poly` for `chow_le_divHom_v3`) for ANY disk `Q`, `lam`, `m`. -/
theorem t2_chow_poly_spec (Q : Disk11) (lam : ℤ) (m : ℤ_[7]) :
    let p := diskParam Q m
    let φ : ℤ_[7] →+* ℚ_[7] := algebraMap ℤ_[7] ℚ_[7]
    let ev := evalPS (7 * m) (dvd_mul_right 7 m)
    ∃ chowP : Polynomial (Polynomial ℚ_[7]),
      (∀ t c : ℚ_[7], qcT2ChowW (-t) 1 c (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) =
        (chowP.eval (Polynomial.C c)).eval t) ∧
      (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ 3) *
        (qcT2ChowW (-t) 1 (lam : ℚ_[7]) (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) /
          t2DenW (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7])) =
        evalMonic (fun i => φ (ev (t2PwPS Q lam i))) t) ∧
      (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (3 - 1)) *
        ((Polynomial.derivative chowP).eval (Polynomial.C (lam : ℚ_[7]))).eval t /
          t2DenW (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) =
        evalQuot (fun i => φ (ev (t2QvPS Q lam i))) t) := by
  intro p φ ev
  let px : ℚ_[7] := p.1; let py : ℚ_[7] := p.2.1; let pz : ℚ_[7] := p.2.2
  have hex : φ (ev (diskSpec Q).xPS) = px := rfl
  have hey : φ (ev (diskSpec Q).yPS) = py := rfl
  have hez : φ (ev (diskSpec Q).zPS) = pz := rfl
  have heL : φ (ev (PowerSeries.C (lam : ℤ_[7]))) = (lam : ℚ_[7]) := by
    dsimp only [ev]; rw [evalPS_C, map_intCast]
  let d0 := t2DenW px py pz
  let e1y := t2E1yw px py pz; let e1z := t2E1w px py pz
  let e2y := t2E2yw px py pz; let e2z := t2E2w px py pz; let m11 := qcT2M11w px py pz
  let e3y := t2E3yw px py pz; let m12 := qcT2M12w px py pz; let m21 := qcT2M21w px py pz; let e3z := t2E3w px py pz
  let P0 : Polynomial ℚ_[7] :=
    Polynomial.C (-d0) * Polynomial.X ^ 3 + Polynomial.C e1y * Polynomial.X ^ 2 +
    Polynomial.C (-e2y) * Polynomial.X + Polynomial.C e3y
  let P1 : Polynomial ℚ_[7] :=
    Polynomial.C e1z * Polynomial.X ^ 2 + Polynomial.C (-m11) * Polynomial.X + Polynomial.C m12
  let P2 : Polynomial ℚ_[7] := Polynomial.C (-e2z) * Polynomial.X + Polynomial.C m21
  let P3 : Polynomial ℚ_[7] := Polynomial.C e3z
  let chowP : Polynomial (Polynomial ℚ_[7]) :=
    Polynomial.C P0 + Polynomial.C P1 * Polynomial.X + Polynomial.C P2 * Polynomial.X ^ 2 +
    Polynomial.C P3 * Polynomial.X ^ 3
  have hden_ev : φ (ev (t2DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) = d0 := by
    simp only [d0, t2DenW, map_add, map_sub, map_mul, map_pow, map_ofNat, hex, hey, hez]
  have hinv_mul : φ (ev (invUnitPS (t2DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)
      (t2DenW_toZMod_ne_zero Q))) * d0 = 1 := by
    have h1 := congrArg (fun x => φ (ev x)) (invUnitPS_mul (t2DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)
      (t2DenW_toZMod_ne_zero Q))
    rw [map_mul, map_mul, map_one, map_one, hden_ev] at h1; exact h1
  have hd0_ne : d0 ≠ 0 := fun h0 => one_ne_zero (by rw [h0, mul_zero] at hinv_mul; exact hinv_mul.symm)
  have hinv_eq : φ (ev (invUnitPS (t2DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)
      (t2DenW_toZMod_ne_zero Q))) = d0⁻¹ := eq_inv_of_mul_eq_one_left hinv_mul
  have h_eval : ∀ t c : ℚ_[7], (chowP.eval (Polynomial.C c)).eval t = qcT2ChowW (-t) 1 c px py pz := by
    intro t c
    simp only [chowP, P0, P1, P2, P3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, qcT2ChowW, d0, e1y, e1z, e2y, e2z, m11, e3y, m12, m21, e3z]
    ring
  have h_deriv : Polynomial.derivative chowP =
      Polynomial.C P1 + 2 * Polynomial.C P2 * Polynomial.X + 3 * Polynomial.C P3 * Polynomial.X ^ 2 := by
    dsimp only [chowP]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
      Polynomial.derivative_X, Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.C_ofNat, zero_add]
    ring
  have hmap_all :
      φ (ev (t2E1yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) = e1y ∧
      φ (ev (t2E1w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) = e1z ∧
      φ (ev (t2E2yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) = e2y ∧
      φ (ev (t2E2w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) = e2z ∧
      φ (ev (qcT2M11w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) = m11 ∧
      φ (ev (t2E3yw (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) = e3y ∧
      φ (ev (qcT2M12w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) = m12 ∧
      φ (ev (qcT2M21w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) = m21 ∧
      φ (ev (t2E3w (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) = e3z := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [e1y, e1z, e2y, e2z, m11, e3y, m12, m21, e3z,
        t2E1yw, t2E1w, t2E2yw, t2E2w, qcT2M11w, t2E3yw, qcT2M12w, qcT2M21w, t2E3w,
        map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hex, hey, hez]
  rcases hmap_all with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hPw0 : φ (ev (t2PwPS Q lam 0)) =
      -(e3y + (lam : ℚ_[7]) * m12 + (lam : ℚ_[7]) ^ 2 * m21 + (lam : ℚ_[7]) ^ 3 * e3z) * d0⁻¹ := by
    change φ (ev (-(t2E3yw _ _ _ + PowerSeries.C (lam : ℤ_[7]) * qcT2M12w _ _ _ +
      PowerSeries.C (lam : ℤ_[7]) ^ 2 * qcT2M21w _ _ _ + PowerSeries.C (lam : ℤ_[7]) ^ 3 * t2E3w _ _ _) *
      invUnitPS _ _)) = _
    simp only [map_mul, map_neg, map_add, map_pow, heL, h6, h7, h8, h9, hinv_eq]
  have hPw1 : φ (ev (t2PwPS Q lam 1)) =
      (e2y + (lam : ℚ_[7]) * m11 + (lam : ℚ_[7]) ^ 2 * e2z) * d0⁻¹ := by
    change φ (ev ((t2E2yw _ _ _ + PowerSeries.C (lam : ℤ_[7]) * qcT2M11w _ _ _ +
      PowerSeries.C (lam : ℤ_[7]) ^ 2 * t2E2w _ _ _) * invUnitPS _ _)) = _
    simp only [map_mul, map_add, map_pow, heL, h3, h4, h5, hinv_eq]
  have hPw2 : φ (ev (t2PwPS Q lam 2)) = -(e1y + (lam : ℚ_[7]) * e1z) * d0⁻¹ := by
    change φ (ev (-(t2E1yw _ _ _ + PowerSeries.C (lam : ℤ_[7]) * t2E1w _ _ _) * invUnitPS _ _)) = _
    simp only [map_mul, map_neg, map_add, heL, h1, h2, hinv_eq]
  have hQv0 : φ (ev (t2QvPS Q lam 0)) =
      (m12 + 2 * (lam : ℚ_[7]) * m21 + 3 * (lam : ℚ_[7]) ^ 2 * e3z) * d0⁻¹ := by
    change φ (ev ((qcT2M12w _ _ _ + 2 * PowerSeries.C (lam : ℤ_[7]) * qcT2M21w _ _ _ +
      3 * PowerSeries.C (lam : ℤ_[7]) ^ 2 * t2E3w _ _ _) * invUnitPS _ _)) = _
    simp only [map_mul, map_add, map_pow, map_ofNat, heL, h7, h8, h9, hinv_eq]
  have hQv1 : φ (ev (t2QvPS Q lam 1)) = -(m11 + 2 * (lam : ℚ_[7]) * e2z) * d0⁻¹ := by
    change φ (ev (-(qcT2M11w _ _ _ + 2 * PowerSeries.C (lam : ℤ_[7]) * t2E2w _ _ _) * invUnitPS _ _)) = _
    simp only [map_mul, map_neg, map_add, map_ofNat, heL, h4, h5, hinv_eq]
  have hQv2 : φ (ev (t2QvPS Q lam 2)) = e1z * d0⁻¹ := by
    change φ (ev (t2E1w _ _ _ * invUnitPS _ _)) = _
    simp only [map_mul, h2, hinv_eq]
  refine ⟨chowP, fun t c => (h_eval t c).symm, fun t => ?_, fun t => ?_⟩
  · simp only [evalMonic, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hPw0, hPw1, hPw2]
    change ((-1 : ℚ_[7]) ^ 3) * (qcT2ChowW (-t) 1 (lam : ℚ_[7]) px py pz / d0) = _
    unfold qcT2ChowW; field_simp [hd0_ne]; ring
  · rw [h_deriv]
    simp only [evalQuot, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hQv0, hQv1, hQv2,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, P1, P2, P3]
    change ((-1 : ℚ_[7]) ^ (3 - 1)) * _ / d0 = _
    field_simp [hd0_ne]; ring

/-- Universal `T₃` Chow-polynomial bridge (`hchow_poly` for `chow_le_divHom_v3`) for ANY disk `Q`, `lam`, `m`. -/
theorem t3_chow_poly_spec (Q : Disk11) (lam : ℤ) (m : ℤ_[7]) :
    let p := diskParam Q m
    let φ : ℤ_[7] →+* ℚ_[7] := algebraMap ℤ_[7] ℚ_[7]
    let ev := evalPS (7 * m) (dvd_mul_right 7 m)
    ∃ chowP : Polynomial (Polynomial ℚ_[7]),
      (∀ t c : ℚ_[7], qcT3ChowW (-t) 1 c (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) =
        (chowP.eval (Polynomial.C c)).eval t) ∧
      (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ 4) *
        (qcT3ChowW (-t) 1 (lam : ℚ_[7]) (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) /
          qcT3DenW (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7])) =
        evalMonic (fun i => φ (ev (t3PwPS Q lam i))) t) ∧
      (∀ t : ℚ_[7], ((-1 : ℚ_[7]) ^ (4 - 1)) *
        ((Polynomial.derivative chowP).eval (Polynomial.C (lam : ℚ_[7]))).eval t /
          qcT3DenW (p.1 : ℚ_[7]) (p.2.1 : ℚ_[7]) (p.2.2 : ℚ_[7]) =
        evalQuot (fun i => φ (ev (t3QvPS Q lam i))) t) := by
  intro p φ ev
  let px : ℚ_[7] := p.1; let py : ℚ_[7] := p.2.1; let pz : ℚ_[7] := p.2.2
  have hex : φ (ev (diskSpec Q).xPS) = px := rfl
  have hey : φ (ev (diskSpec Q).yPS) = py := rfl
  have hez : φ (ev (diskSpec Q).zPS) = pz := rfl
  have heL : φ (ev (PowerSeries.C (lam : ℤ_[7]))) = (lam : ℚ_[7]) := by
    dsimp only [ev]; rw [evalPS_C, map_intCast]
  let c : Fin 15 → ℚ_[7] := fun k => qcEvalDeg5 (qcT3CwVec k) px py pz
  let d0 := c 0
  let P0 : Polynomial ℚ_[7] :=
    Polynomial.C d0 * Polynomial.X ^ 4 + Polynomial.C (-(c 5)) * Polynomial.X ^ 3 +
    Polynomial.C (c 9) * Polynomial.X ^ 2 + Polynomial.C (-(c 12)) * Polynomial.X + Polynomial.C (c 14)
  let P1 : Polynomial ℚ_[7] :=
    Polynomial.C (-(c 1)) * Polynomial.X ^ 3 + Polynomial.C (c 6) * Polynomial.X ^ 2 +
    Polynomial.C (-(c 10)) * Polynomial.X + Polynomial.C (c 13)
  let P2 : Polynomial ℚ_[7] :=
    Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (-(c 7)) * Polynomial.X + Polynomial.C (c 11)
  let P3 : Polynomial ℚ_[7] := Polynomial.C (-(c 3)) * Polynomial.X + Polynomial.C (c 8)
  let P4 : Polynomial ℚ_[7] := Polynomial.C (c 4)
  let chowP : Polynomial (Polynomial ℚ_[7]) :=
    Polynomial.C P0 + Polynomial.C P1 * Polynomial.X + Polynomial.C P2 * Polynomial.X ^ 2 +
    Polynomial.C P3 * Polynomial.X ^ 3 + Polynomial.C P4 * Polynomial.X ^ 4
  have hmap_c : ∀ k : Fin 15,
      φ (ev (qcEvalDeg5 (qcT3CwVec k) (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) = c k := fun k => by
    rw [map_qcEvalDeg5_fn ev (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _),
        map_qcEvalDeg5_fn φ (map_zero _) (map_add _) (map_mul _) (map_one _) (map_intCast _),
        hex, hey, hez]
  have hinv_mul : φ (ev (invUnitPS (qcT3DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)
      (t3DenW_toZMod_ne_zero Q))) * d0 = 1 := by
    have h1 := congrArg (fun x => φ (ev x)) (invUnitPS_mul (qcT3DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)
      (t3DenW_toZMod_ne_zero Q))
    rw [map_mul, map_mul, map_one, map_one] at h1
    have hd : φ (ev (qcT3DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)) = d0 := hmap_c 0
    rwa [hd] at h1
  have hd0_ne : d0 ≠ 0 := fun h0 => one_ne_zero (by rw [h0, mul_zero] at hinv_mul; exact hinv_mul.symm)
  have hinv_eq : φ (ev (invUnitPS (qcT3DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS)
      (t3DenW_toZMod_ne_zero Q))) = d0⁻¹ := eq_inv_of_mul_eq_one_left hinv_mul
  have h_eval : ∀ t cc : ℚ_[7], (chowP.eval (Polynomial.C cc)).eval t = qcT3ChowW (-t) 1 cc px py pz := by
    intro t cc
    simp only [chowP, P0, P1, P2, P3, P4, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, qcT3ChowW, d0, c]
    ring
  have h_deriv : Polynomial.derivative chowP =
      Polynomial.C P1 + 2 * Polynomial.C P2 * Polynomial.X + 3 * Polynomial.C P3 * Polynomial.X ^ 2 +
      4 * Polynomial.C P4 * Polynomial.X ^ 3 := by
    dsimp only [chowP]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
      Polynomial.derivative_X, Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.C_ofNat, zero_add]
    ring
  let gPS : Fin 15 → PowerSeries ℤ_[7] := fun k =>
    qcEvalDeg5 (qcT3CwVec k) (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS *
      invUnitPS (qcT3DenW (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) (t3DenW_toZMod_ne_zero Q)
  have hmap_g : ∀ k : Fin 15, φ (ev (gPS k)) = c k * d0⁻¹ := fun k => by
    dsimp only [gPS]; rw [map_mul, map_mul, hmap_c k, hinv_eq]
  have hPw0 : φ (ev (t3PwPS Q lam 0)) =
      c 14 * d0⁻¹ + (lam : ℚ_[7]) * (c 13 * d0⁻¹) + (lam : ℚ_[7]) ^ 2 * (c 11 * d0⁻¹) +
      (lam : ℚ_[7]) ^ 3 * (c 8 * d0⁻¹) + (lam : ℚ_[7]) ^ 4 * (c 4 * d0⁻¹) := by
    change φ (ev (gPS 14 + PowerSeries.C (lam : ℤ_[7]) * gPS 13 +
      PowerSeries.C (lam : ℤ_[7]) ^ 2 * gPS 11 + PowerSeries.C (lam : ℤ_[7]) ^ 3 * gPS 8 +
      PowerSeries.C (lam : ℤ_[7]) ^ 4 * gPS 4)) = _
    simp only [map_add, map_mul, map_pow, heL, hmap_g]
  have hPw1 : φ (ev (t3PwPS Q lam 1)) =
      -(c 12 * d0⁻¹ + (lam : ℚ_[7]) * (c 10 * d0⁻¹) + (lam : ℚ_[7]) ^ 2 * (c 7 * d0⁻¹) +
      (lam : ℚ_[7]) ^ 3 * (c 3 * d0⁻¹)) := by
    change φ (ev (-(gPS 12 + PowerSeries.C (lam : ℤ_[7]) * gPS 10 +
      PowerSeries.C (lam : ℤ_[7]) ^ 2 * gPS 7 + PowerSeries.C (lam : ℤ_[7]) ^ 3 * gPS 3))) = _
    simp only [map_neg, map_add, map_mul, map_pow, heL, hmap_g]
  have hPw2 : φ (ev (t3PwPS Q lam 2)) =
      c 9 * d0⁻¹ + (lam : ℚ_[7]) * (c 6 * d0⁻¹) + (lam : ℚ_[7]) ^ 2 * (c 2 * d0⁻¹) := by
    change φ (ev (gPS 9 + PowerSeries.C (lam : ℤ_[7]) * gPS 6 +
      PowerSeries.C (lam : ℤ_[7]) ^ 2 * gPS 2)) = _
    simp only [map_add, map_mul, map_pow, heL, hmap_g]
  have hPw3 : φ (ev (t3PwPS Q lam 3)) = -(c 5 * d0⁻¹ + (lam : ℚ_[7]) * (c 1 * d0⁻¹)) := by
    change φ (ev (-(gPS 5 + PowerSeries.C (lam : ℤ_[7]) * gPS 1))) = _
    simp only [map_neg, map_add, map_mul, heL, hmap_g]
  have hQv0 : φ (ev (t3QvPS Q lam 0)) =
      -(c 13 * d0⁻¹ + 2 * (lam : ℚ_[7]) * (c 11 * d0⁻¹) + 3 * (lam : ℚ_[7]) ^ 2 * (c 8 * d0⁻¹) +
      4 * (lam : ℚ_[7]) ^ 3 * (c 4 * d0⁻¹)) := by
    change φ (ev (-(gPS 13 + 2 * PowerSeries.C (lam : ℤ_[7]) * gPS 11 +
      3 * PowerSeries.C (lam : ℤ_[7]) ^ 2 * gPS 8 + 4 * PowerSeries.C (lam : ℤ_[7]) ^ 3 * gPS 4))) = _
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, heL, hmap_g]
  have hQv1 : φ (ev (t3QvPS Q lam 1)) =
      c 10 * d0⁻¹ + 2 * (lam : ℚ_[7]) * (c 7 * d0⁻¹) + 3 * (lam : ℚ_[7]) ^ 2 * (c 3 * d0⁻¹) := by
    change φ (ev (gPS 10 + 2 * PowerSeries.C (lam : ℤ_[7]) * gPS 7 +
      3 * PowerSeries.C (lam : ℤ_[7]) ^ 2 * gPS 3)) = _
    simp only [map_add, map_mul, map_pow, map_ofNat, heL, hmap_g]
  have hQv2 : φ (ev (t3QvPS Q lam 2)) = -(c 6 * d0⁻¹ + 2 * (lam : ℚ_[7]) * (c 2 * d0⁻¹)) := by
    change φ (ev (-(gPS 6 + 2 * PowerSeries.C (lam : ℤ_[7]) * gPS 2))) = _
    simp only [map_neg, map_add, map_mul, map_ofNat, heL, hmap_g]
  have hQv3 : φ (ev (t3QvPS Q lam 3)) = c 1 * d0⁻¹ := hmap_g 1
  refine ⟨chowP, fun t cc => (h_eval t cc).symm, fun t => ?_, fun t => ?_⟩
  · simp only [evalMonic, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 from rfl, hPw0, hPw1, hPw2, hPw3]
    change ((-1 : ℚ_[7]) ^ 4) * (qcT3ChowW (-t) 1 (lam : ℚ_[7]) px py pz / d0) = _
    unfold qcT3ChowW; field_simp [hd0_ne]; ring
  · rw [h_deriv]
    simp only [evalQuot, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 from rfl, hQv0, hQv1, hQv2, hQv3,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, P1, P2, P3, P4]
    change ((-1 : ℚ_[7]) ^ (4 - 1)) * _ / d0 = _
    field_simp [hd0_ne]; ring

/-! ## Section 3: Universal `ModSer5` Certification Helpers (`solveMatPS`, `shiftPS`, `henselRootPSFrom`) -/

/-- Certify `toModSer5 (invUnitPS u hu) = uInv` via a single multiplication check `u5 * uInv = 1`. -/
lemma toModSer5_invUnitPS_of_mul (u : PowerSeries ℤ_[7])
    (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0)
    (uInv : ModSer5) (hmul : toModSer5 u * uInv = 1) :
    toModSer5 (invUnitPS u hu) = uInv := by
  have h1 : toModSer5 (invUnitPS u hu) * toModSer5 u = 1 := by
    rw [← map_mul, invUnitPS_mul, map_one]
  calc toModSer5 (invUnitPS u hu)
      = toModSer5 (invUnitPS u hu) * (toModSer5 u * uInv) := by rw [hmul, mul_one]
    _ = (toModSer5 (invUnitPS u hu) * toModSer5 u) * uInv := by ring
    _ = uInv := by rw [h1, one_mul]

/-- Certify `hM_det` and `toModSer5 (solveMatPS M hM_det rhs s) = beta5 s` via `M5 *ᵥ beta5 = rhs5`. -/
lemma toModSer5_solveMatPS_of_mulVec {d : ℕ}
    (M : Matrix (Fin d) (Fin d) (PowerSeries ℤ_[7])) (rhs : Fin d → PowerSeries ℤ_[7])
    (M5 : Matrix (Fin d) (Fin d) ModSer5) (rhs5 beta5 : Fin d → ModSer5)
    (hM : ∀ i j, toModSer5 (M i j) = M5 i j)
    (hrhs : ∀ i, toModSer5 (rhs i) = rhs5 i)
    (hdet5 : mod5To7 M5.det.c0 ≠ 0)
    (hsol : M5 *ᵥ beta5 = rhs5) :
    ∃ hdet : PadicInt.toZMod (PowerSeries.constantCoeff M.det) ≠ 0,
      ∀ s : Fin d, toModSer5 (solveMatPS M hdet rhs s) = beta5 s := by
  have hMmap : toModSer5.mapMatrix M = M5 := Matrix.ext fun i j => hM i j
  have hdet_eq : toModSer5 M.det = M5.det := by
    rw [← hMmap]; exact RingHom.map_det toModSer5 M
  have hdet : PadicInt.toZMod (PowerSeries.constantCoeff M.det) ≠ 0 := by
    rw [← toZMod_comp_toZModPow 5 (by omega), ← PowerSeries.coeff_zero_eq_constantCoeff]
    change mod5To7 (toModSer5 M.det).c0 ≠ 0; rwa [hdet_eq]
  refine ⟨hdet, fun s => ?_⟩
  let invM5 : Matrix (Fin d) (Fin d) ModSer5 := modSer5Inv M5.det • M5.adjugate
  have hinv_mul : invM5 * M5 = 1 := by
    dsimp only [invM5]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, modSer5Inv_mul _ hdet5, one_smul]
  have hms : M5 *ᵥ (fun j => toModSer5 (solveMatPS M hdet rhs j)) = rhs5 := by
    have h1 := mulVec_solveMatPS M hdet rhs
    funext i
    have hi := congrArg toModSer5 (congrFun h1 i)
    rw [hrhs i] at hi
    simpa [Matrix.mulVec, dotProduct, map_sum, map_mul, hM] using hi
  have hdiff : M5 *ᵥ (fun j => toModSer5 (solveMatPS M hdet rhs j)) = M5 *ᵥ beta5 := hms.trans hsol.symm
  have hmul := congrArg (invM5 *ᵥ ·) hdiff
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  exact congrFun hmul s

/-- Shift `ModSerN 9` by `7 * m4` into `ModSer5` (exact mod `7^5` since `(7*m4)^5 ≡ 0 mod 7^5`). -/
def shiftModSer9To5 (f : ModSerN 9) (m4 : ℕ) : ModSer5 :=
  let t : ZMod (7 ^ 5) := 7 * (m4 : ZMod (7 ^ 5))
  let t2 := t * t; let t3 := t2 * t; let t4 := t3 * t
  let c : Fin 9 → ZMod (7 ^ 5) := fun i => f.coeff i
  ⟨c 0 + c 1 * t + c 2 * t2 + c 3 * t3 + c 4 * t4,
   c 1 + 2 * c 2 * t + 3 * c 3 * t2 + 4 * c 4 * t3 + 5 * c 5 * t4,
   c 2 + 3 * c 3 * t + 6 * c 4 * t2 + 10 * c 5 * t3 + 15 * c 6 * t4,
   c 3 + 4 * c 4 * t + 10 * c 5 * t2 + 20 * c 6 * t3 + 35 * c 7 * t4,
   c 4 + 5 * c 5 * t + 15 * c 6 * t2 + 35 * c 7 * t3 + 70 * c 8 * t4⟩

lemma toModSer5_shiftPS_eq (f : PowerSeries ℤ_[7]) (f9 : ModSerN 9) (m0 : ℤ_[7]) (m4 : ℕ)
    (hf9 : toModSerN 9 f = f9) (hm4 : PadicInt.toZModPow 4 m0 = (m4 : ZMod (7 ^ 4))) :
    toModSer5 (shiftPS m0 f) = shiftModSer9To5 f9 m4 := by
  have ht : PadicInt.toZModPow 5 (7 * m0) = 7 * (m4 : ZMod (7 ^ 5)) := by
    rw [map_mul, map_ofNat]
    have h4 : mod5To4 (PadicInt.toZModPow 5 m0) = mod5To4 (m4 : ZMod (7 ^ 5)) := by
      rw [mod5To4_toZModPow5, hm4, map_natCast]
    exact seven_mul_eq_of_mod5To4 h4
  have h7n : ‖(7 : ℤ_[7])‖ = (7 : ℝ)⁻¹ := by
    rw [PadicInt.norm_def, show ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) from rfl]
    simpa using padic_norm_seven_pow 1
  have hck : ∀ k : ℕ, (hk : k < 5) →
      PadicInt.toZModPow 5 (PowerSeries.coeff k (shiftPS m0 f)) =
        ∑ r : Fin 5,
          ((Nat.choose (k + r.1) k : ℕ) : ZMod (7 ^ 5)) *
            f9.coeff ⟨k + r.1, by omega⟩ * (7 * (m4 : ZMod (7 ^ 5))) ^ r.1 := fun k hk => by
    rw [coeff_shiftPS]
    have hsum : Summable (fun r : ℕ => ((Nat.choose (k + r) k : ℕ) : ℤ_[7]) *
        PowerSeries.coeff (k + r) f * (7 * m0) ^ r) := by
      have h7m : ‖(7 : ℤ_[7]) * m0‖ ≤ (7 : ℝ)⁻¹ := by
        rw [norm_mul, h7n]
        exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one m0)
      refine Summable.of_norm_bounded
        (summable_geometric_of_lt_one (by positivity) (by norm_num : (7 : ℝ)⁻¹ < 1)) fun r => ?_
      rw [norm_mul, norm_mul, norm_pow]
      calc ‖((Nat.choose (k + r) k : ℕ) : ℤ_[7])‖ * ‖PowerSeries.coeff (k + r) f‖ * ‖7 * m0‖ ^ r
          ≤ 1 * 1 * ((7 : ℝ)⁻¹) ^ r := by
            gcongr; exact PadicInt.norm_le_one _; exact PadicInt.norm_le_one _
        _ = ((7 : ℝ)⁻¹) ^ r := by ring
    rw [← hsum.sum_add_tsum_nat_add 5, map_add, map_sum]
    have htail : (7 : ℤ_[7]) ^ 5 ∣ ∑' r : ℕ, ((Nat.choose (k + (r + 5)) k : ℕ) : ℤ_[7]) *
        PowerSeries.coeff (k + (r + 5)) f * (7 * m0) ^ (r + 5) := by
      rw [← norm_le_seven_neg_pow_iff_dvd]
      refine norm_tsum_le_of_forall_norm_le (by positivity) ((summable_nat_add_iff 5).mpr hsum) fun r => ?_
      rw [norm_le_seven_neg_pow_iff_dvd]
      refine dvd_mul_of_dvd_right ?_ _
      rw [mul_pow]; exact dvd_mul_of_dvd_left (pow_dvd_pow 7 (by omega)) _
    rw [(toZModPow_eq_zero_iff_dvd_seven_pow 5 _).mpr htail, add_zero]
    rw [Fin.sum_univ_five, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hterm : ∀ r : ℕ, (hr : r < 5) →
        PadicInt.toZModPow 5 (((Nat.choose (k + r) k : ℕ) : ℤ_[7]) * PowerSeries.coeff (k + r) f * (7 * m0) ^ r) =
        ((Nat.choose (k + r) k : ℕ) : ZMod (7 ^ 5)) * f9.coeff ⟨k + r, by omega⟩ *
          (7 * (m4 : ZMod (7 ^ 5))) ^ r := fun r hr => by
      rw [map_mul, map_mul, map_natCast, map_pow, ht, ← hf9]; rfl
    rw [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega), hterm 4 (by omega)]
    rfl
  apply ModSer5.ext
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 0 (shiftPS m0 f)) = _
    rw [hck 0 (by omega)]; simp [shiftModSer9To5, Fin.sum_univ_five]; ring
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 1 (shiftPS m0 f)) = _
    rw [hck 1 (by omega)]; simp [shiftModSer9To5, Fin.sum_univ_five]; ring
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 2 (shiftPS m0 f)) = _
    rw [hck 2 (by omega)]; simp [shiftModSer9To5, Fin.sum_univ_five, Nat.choose]; ring
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 3 (shiftPS m0 f)) = _
    rw [hck 3 (by omega)]; simp [shiftModSer9To5, Fin.sum_univ_five, Nat.choose]; ring
  · change PadicInt.toZModPow 5 (PowerSeries.coeff 4 (shiftPS m0 f)) = _
    rw [hck 4 (by omega)]; simp [shiftModSer9To5, Fin.sum_univ_five, Nat.choose]; ring

/-- Computable Hensel root evaluation `m4 + x * (s1 + 7*s2*x + 49*s3*x^2 + 343*s4*x^3)` mod `7^5`. -/
def henselM5 (m4 : ℕ) (s5 : ModSer5) (x : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  (m4 : ZMod (7 ^ 5)) + x * (s5.c1 + 7 * s5.c2 * x + 49 * s5.c3 * x ^ 2 + 343 * s5.c4 * x ^ 3)

private lemma modSer5_comp_of_c0_zero (f s : ModSer5) (hs : s.c0 = 0) :
    f.comp s =
      ⟨f.c0,
       f.c1 * s.c1,
       f.c1 * s.c2 + f.c2 * s.c1 ^ 2,
       f.c1 * s.c3 + 2 * f.c2 * s.c1 * s.c2 + f.c3 * s.c1 ^ 3,
       f.c1 * s.c4 + f.c2 * (2 * s.c1 * s.c3 + s.c2 ^ 2) + 3 * f.c3 * s.c1 ^ 2 * s.c2 + f.c4 * s.c1 ^ 4⟩ := by
  rcases f with ⟨f0, f1, f2, f3, f4⟩
  rcases s with ⟨s0, s1, s2, s3, s4⟩
  dsimp only at hs; subst hs
  have hp2 : ∀ u : ModSer5, u ^ 2 = u * u := fun u => sq u
  have hp3 : ∀ u : ModSer5, u ^ 3 = u * u * u := fun u => by ring
  have hp4 : ∀ u : ModSer5, u ^ 4 = u * u * u * u := fun u => by ring
  unfold ModSer5.comp
  rw [hp2, hp3, hp4]
  apply ModSer5.ext <;> simp [ModSer5.ofConst] <;> ring

private lemma modSer5_comp_sub_coeff {f s1 s2 : ModSer5} (hs1 : s1.c0 = 0) (hs2 : s2.c0 = 0) :
    (f.comp s1 - f.comp s2).c0 = 0 ∧
    (f.comp s1 - f.comp s2).c1 = f.c1 * (s1.c1 - s2.c1) ∧
    (s1.c1 = s2.c1 → (f.comp s1 - f.comp s2).c2 = f.c1 * (s1.c2 - s2.c2)) ∧
    (s1.c1 = s2.c1 → s1.c2 = s2.c2 → (f.comp s1 - f.comp s2).c3 = f.c1 * (s1.c3 - s2.c3)) ∧
    (s1.c1 = s2.c1 → s1.c2 = s2.c2 → s1.c3 = s2.c3 → (f.comp s1 - f.comp s2).c4 = f.c1 * (s1.c4 - s2.c4)) := by
  rw [modSer5_comp_of_c0_zero f s1 hs1, modSer5_comp_of_c0_zero f s2 hs2]
  refine ⟨by simp, by simp; ring, fun h1 => by simp [h1]; ring,
    fun h1 h2 => by simp [h1, h2]; ring, fun h1 h2 h3 => by simp [h1, h2, h3]; ring⟩

/-- **Universal `ModSer5` Uniqueness for `henselRootPSFrom`**:
just check `evalV d F5 (xS.comp s5) (yS.comp s5) (zS.comp s5) = 0` by `decide +kernel`. -/
theorem toModSer5_henselRootPSFrom_eq (d : ℕ) (F : Stage2.V d (PowerSeries ℤ_[7])) (R : Disk11)
    (m0 : ℤ_[7])
    (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0) (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) ≠ 0)
    (F5 : Stage2.V d ModSer5) (hF5 : ∀ e, toModSer5 (F e) = F5 e)
    (xS yS zS : ModSer5)
    (hxS : toModSer5 (shiftPS m0 (diskSpec R).xPS) = xS)
    (hyS : toModSer5 (shiftPS m0 (diskSpec R).yPS) = yS)
    (hzS : toModSer5 (shiftPS m0 (diskSpec R).zPS) = zS)
    (s5 : ModSer5) (hs5_0 : s5.c0 = 0)
    (hvan5 : Stage2.evalV d F5 (xS.comp s5) (yS.comp s5) (zS.comp s5) = 0) :
    toModSer5 (henselRootPSFrom d F R m0 h0 h1) = s5 := by
  let s := henselRootPSFrom d F R m0 h0 h1
  have hs0 : PowerSeries.constantCoeff s = 0 := constantCoeff_henselRootPSFrom d F R m0 h0 h1
  let sA : ModSer5 := toModSer5 s
  have hsA0 : sA.c0 = 0 := by
    change PadicInt.toZModPow 5 (PowerSeries.coeff 0 s) = 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hs0, map_zero]
  have hvanA : Stage2.evalV d F5 (xS.comp sA) (yS.comp sA) (zS.comp sA) = 0 := by
    have hv := congrArg toModSer5 (evalV_BivShiftPS_henselRootPSFrom d F R m0 h0 h1)
    rw [map_zero, evalV_BivShiftPS, Stage2.mapV_evalV,
      toModSer5_compPS _ _ hs0, toModSer5_compPS _ _ hs0, toModSer5_compPS _ _ hs0,
      hxS, hyS, hzS] at hv
    have hmapF : Stage2.mapV d toModSer5 F = F5 := funext hF5
    rwa [hmapF] at hv
  have hcomp_mul : ∀ a b u : ModSer5, u.c0 = 0 → (a * b).comp u = a.comp u * b.comp u := fun a b u hu => by
    rw [modSer5_comp_of_c0_zero (a * b) u hu, modSer5_comp_of_c0_zero a u hu, modSer5_comp_of_c0_zero b u hu]
    rcases a with ⟨a0, a1, a2, a3, a4⟩; rcases b with ⟨b0, b1, b2, b3, b4⟩; rcases u with ⟨u0, u1, u2, u3, u4⟩
    apply ModSer5.ext <;> simp [ModSer5.mul_c0, ModSer5.mul_c1, ModSer5.mul_c2, ModSer5.mul_c3, ModSer5.mul_c4] <;> ring
  have hcomp_pow : ∀ (a u : ModSer5) (k : ℕ), u.c0 = 0 → (a ^ k).comp u = (a.comp u) ^ k := fun a u k hu => by
    induction k with
    | zero => rw [pow_zero, pow_zero, modSer5_comp_of_c0_zero 1 u hu]; apply ModSer5.ext <;> simp
    | succ r ih => rw [pow_succ, pow_succ, hcomp_mul _ _ _ hu, ih]
  let monS : Stage2.ReducedMon d → ModSer5 := fun e => xS ^ e.1.1 * yS ^ e.1.2.1 * zS ^ e.1.2.2
  have hev_eq : ∀ u : ModSer5, u.c0 = 0 →
      Stage2.evalV d F5 (xS.comp u) (yS.comp u) (zS.comp u) =
        ∑ e : Stage2.ReducedMon d, F5 e * (monS e).comp u := fun u hu => by
    unfold Stage2.evalV
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [monS]
    rw [hcomp_mul _ _ _ hu, hcomp_mul _ _ _ hu, hcomp_pow _ _ _ hu, hcomp_pow _ _ _ hu, hcomp_pow _ _ _ hu]
    ring
  let c1_deriv : ZMod (7 ^ 5) := ∑ e : Stage2.ReducedMon d, (F5 e).c0 * (monS e).c1
  have hsum_c : ∀ (idx : ModSer5 → ZMod (7 ^ 5)), (idx 0 = 0) → (∀ a b, idx (a + b) = idx a + idx b) →
      ∀ (S : Finset (Stage2.ReducedMon d)) (g : Stage2.ReducedMon d → ModSer5),
        idx (∑ e ∈ S, g e) = ∑ e ∈ S, idx (g e) := fun idx h0 ha S g => by
    induction S using Finset.induction_on with
    | empty => exact h0
    | insert a S hn ih => rw [Finset.sum_insert hn, Finset.sum_insert hn, ha, ih]
  have hc1_eq : c1_deriv = PadicInt.toZModPow 5
      (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) := by
    have hsh : shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) =
        Stage2.evalV d (Stage2.mapV d PowerSeries.C (Stage2.mapV d PowerSeries.constantCoeff F))
          (shiftPS m0 (diskSpec R).xPS) (shiftPS m0 (diskSpec R).yPS) (shiftPS m0 (diskSpec R).zPS) := by
      rw [evalV_PS, Stage2.mapV_evalV]
      congr 1; funext e; simp [Stage2.mapV, shiftPS_C]
    have hps := congrArg toModSer5 hsh
    have h1' := congrArg ModSer5.c1 hps
    rw [Stage2.mapV_evalV, hxS, hyS, hzS] at h1'
    change c1_deriv = (toModSer5 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))).c1
    rw [h1']; unfold Stage2.evalV
    rw [hsum_c ModSer5.c1 rfl (fun _ _ => rfl)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hfe : toModSer5 (PowerSeries.C (PowerSeries.constantCoeff (F e))) =
        ⟨(F5 e).c0, 0, 0, 0, 0⟩ := by
      rw [← hF5 e]; apply ModSer5.ext <;>
        simp [toModSer5, PowerSeries.coeff_zero_eq_constantCoeff]
    have hm : Stage2.mapV d toModSer5 (Stage2.mapV d PowerSeries.C (Stage2.mapV d PowerSeries.constantCoeff F)) e =
        ⟨(F5 e).c0, 0, 0, 0, 0⟩ := by simpa [Stage2.mapV] using hfe
    rw [hm]
    have hassoc : (⟨(F5 e).c0, 0, 0, 0, 0⟩ : ModSer5) * xS ^ e.1.1 * yS ^ e.1.2.1 * zS ^ e.1.2.2 =
        ⟨(F5 e).c0, 0, 0, 0, 0⟩ * monS e := by dsimp only [monS]; ring
    rw [hassoc, ModSer5.mul_c1 ⟨(F5 e).c0, 0, 0, 0, 0⟩ (monS e)]; ring
  have hc1_unit : mod5To7 c1_deriv ≠ 0 := by
    rw [hc1_eq]; change ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) _ ≠ 0
    rwa [toZMod_comp_toZModPow 5 (by omega)]
  have hcancel : ∀ x : ZMod (7 ^ 5), c1_deriv * x = 0 → x = 0 := fun x hx => by
    have hinv := zmod5_mul_inv_of_mod7 hc1_unit
    calc x = (c1_deriv * c1_deriv⁻¹) * x := by rw [hinv, one_mul]
      _ = c1_deriv⁻¹ * (c1_deriv * x) := by ring
      _ = 0 := by rw [hx, mul_zero]
  have hdiff : ∑ e : Stage2.ReducedMon d, F5 e * ((monS e).comp sA - (monS e).comp s5) = 0 := by
    have h := congrArg₂ (· - ·) hvanA hvan5
    rw [sub_self, hev_eq sA hsA0, hev_eq s5 hs5_0, ← Finset.sum_sub_distrib] at h
    rw [← h]; refine Finset.sum_congr rfl fun e _ => by ring
  have hd0 : ∀ e, ((monS e).comp sA - (monS e).comp s5).c0 = 0 := fun e =>
    (modSer5_comp_sub_coeff hsA0 hs5_0).1
  have heq1 : sA.c1 = s5.c1 := sub_eq_zero.mp (hcancel _ (by
    have h := congrArg ModSer5.c1 hdiff
    rw [hsum_c ModSer5.c1 rfl (fun _ _ => rfl)] at h
    have hterm : ∀ e, (F5 e * ((monS e).comp sA - (monS e).comp s5)).c1 =
        (F5 e).c0 * (monS e).c1 * (sA.c1 - s5.c1) := fun e => by
      rw [ModSer5.mul_c1, hd0 e, mul_zero, add_zero, (modSer5_comp_sub_coeff hsA0 hs5_0).2.1]; ring
    simp_rw [hterm, ← Finset.sum_mul] at h; exact h))
  have hd1 : ∀ e, ((monS e).comp sA - (monS e).comp s5).c1 = 0 := fun e => by
    rw [(modSer5_comp_sub_coeff hsA0 hs5_0).2.1, heq1, sub_self, mul_zero]
  have heq2 : sA.c2 = s5.c2 := sub_eq_zero.mp (hcancel _ (by
    have h := congrArg ModSer5.c2 hdiff
    rw [hsum_c ModSer5.c2 rfl (fun _ _ => rfl)] at h
    have hterm : ∀ e, (F5 e * ((monS e).comp sA - (monS e).comp s5)).c2 =
        (F5 e).c0 * (monS e).c1 * (sA.c2 - s5.c2) := fun e => by
      rw [ModSer5.mul_c2, hd0 e, hd1 e, mul_zero, mul_zero, add_zero, add_zero,
        (modSer5_comp_sub_coeff hsA0 hs5_0).2.2.1 heq1]; ring
    simp_rw [hterm, ← Finset.sum_mul] at h; exact h))
  have hd2 : ∀ e, ((monS e).comp sA - (monS e).comp s5).c2 = 0 := fun e => by
    rw [(modSer5_comp_sub_coeff hsA0 hs5_0).2.2.1 heq1, heq2, sub_self, mul_zero]
  have heq3 : sA.c3 = s5.c3 := sub_eq_zero.mp (hcancel _ (by
    have h := congrArg ModSer5.c3 hdiff
    rw [hsum_c ModSer5.c3 rfl (fun _ _ => rfl)] at h
    have hterm : ∀ e, (F5 e * ((monS e).comp sA - (monS e).comp s5)).c3 =
        (F5 e).c0 * (monS e).c1 * (sA.c3 - s5.c3) := fun e => by
      rw [ModSer5.mul_c3, hd0 e, hd1 e, hd2 e, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero,
        (modSer5_comp_sub_coeff hsA0 hs5_0).2.2.2.1 heq1 heq2]; ring
    simp_rw [hterm, ← Finset.sum_mul] at h; exact h))
  have hd3 : ∀ e, ((monS e).comp sA - (monS e).comp s5).c3 = 0 := fun e => by
    rw [(modSer5_comp_sub_coeff hsA0 hs5_0).2.2.2.1 heq1 heq2, heq3, sub_self, mul_zero]
  have heq4 : sA.c4 = s5.c4 := sub_eq_zero.mp (hcancel _ (by
    have h := congrArg ModSer5.c4 hdiff
    rw [hsum_c ModSer5.c4 rfl (fun _ _ => rfl)] at h
    have hterm : ∀ e, (F5 e * ((monS e).comp sA - (monS e).comp s5)).c4 =
        (F5 e).c0 * (monS e).c1 * (sA.c4 - s5.c4) := fun e => by
      rw [ModSer5.mul_c4, hd0 e, hd1 e, hd2 e, hd3 e, mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, add_zero,
        (modSer5_comp_sub_coeff hsA0 hs5_0).2.2.2.2 heq1 heq2 heq3]; ring
    simp_rw [hterm, ← Finset.sum_mul] at h; exact h))
  exact ModSer5.ext (hsA0.trans hs5_0.symm) heq1 heq2 heq3 heq4

/-- Exact `mod5To4` characterization of `m0 + m * evalPS (7*m) (henselRootPSFromTilde ...)`. -/
lemma mod5To4_henselRoot_eq {d : ℕ} {F : Stage2.V d (PowerSeries ℤ_[7])} {R : Disk11}
    {m0 : ℤ_[7]} {m4 : ℕ} {s5 : ModSer5}
    (h0 : evalPS (7 * m0) (dvd_mul_right 7 m0) (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R) = 0)
    (h1 : PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS m0 (evalV_PS d (Stage2.mapV d PowerSeries.constantCoeff F) R))) ≠ 0)
    (hm4 : PadicInt.toZModPow 4 m0 = (m4 : ZMod (7 ^ 4)))
    (hs5 : toModSer5 (henselRootPSFrom d F R m0 h0 h1) = s5) (m : ℤ_[7]) :
    mod5To4 (PadicInt.toZModPow 5 (m0 + m * evalPS (7 * m) (dvd_mul_right 7 m)
      (henselRootPSFromTilde d F R m0 h0 h1))) =
    mod5To4 (henselM5 m4 s5 (PadicInt.toZModPow 5 m)) := by
  let sTilde := henselRootPSFromTilde d F R m0 h0 h1
  have hst : toModSer5 sTilde = ⟨s5.c1, s5.c2, s5.c3, s5.c4, (toModSer5 sTilde).c4⟩ := by
    apply ModSer5.ext
    · change PadicInt.toZModPow 5 (PowerSeries.coeff 0 sTilde) = s5.c1
      rw [← hs5]; exact congrArg (PadicInt.toZModPow 5) (coeff_divXPowPS 1 _ _ 0)
    · change PadicInt.toZModPow 5 (PowerSeries.coeff 1 sTilde) = s5.c2
      rw [← hs5]; exact congrArg (PadicInt.toZModPow 5) (coeff_divXPowPS 1 _ _ 1)
    · change PadicInt.toZModPow 5 (PowerSeries.coeff 2 sTilde) = s5.c3
      rw [← hs5]; exact congrArg (PadicInt.toZModPow 5) (coeff_divXPowPS 1 _ _ 2)
    · change PadicInt.toZModPow 5 (PowerSeries.coeff 3 sTilde) = s5.c4
      rw [← hs5]; exact congrArg (PadicInt.toZModPow 5) (coeff_divXPowPS 1 _ _ 3)
    · rfl
  rw [map_add, map_mul, toZModPow5_evalPS_seven_mul, hst]
  simp only [henselM5, evalModSer5AtSevenMul, map_add, map_mul, map_pow, map_natCast, map_ofNat,
    mod5To4_toZModPow5, hm4]
  have h74 : (7 : ZMod (7 ^ 4)) ^ 4 = 0 := by decide
  linear_combination mod5To4 (toModSer5 sTilde).c4 * (PadicInt.toZModPow 4 m) ^ 5 * h74

/-- 5-line Taylor uniqueness mod `7^4`: if `evalModSer5AtSevenMul f u₁ = evalModSer5AtSevenMul f u₂`
and `mod5To7 f.c1 ≠ 0`, then `mod5To4 u₁ = mod5To4 u₂`. -/
lemma mod5To4_eq_of_evalModSer5AtSevenMul_eq (f : ModSer5) (hc1 : mod5To7 f.c1 ≠ 0)
    (u1 u2 : ZMod (7 ^ 5))
    (heq : evalModSer5AtSevenMul f u1 = evalModSer5AtSevenMul f u2) :
    mod5To4 u1 = mod5To4 u2 := by
  have hdiff : 7 * (u1 - u2) *
      (f.c1 + 7 * f.c2 * (u1 + u2) + 49 * f.c3 * (u1 ^ 2 + u1 * u2 + u2 ^ 2) +
        343 * f.c4 * (u1 ^ 3 + u1 ^ 2 * u2 + u1 * u2 ^ 2 + u2 ^ 3)) = 0 := by
    have h := sub_eq_zero.mpr heq
    unfold evalModSer5AtSevenMul at h
    linear_combination h
  set g := f.c1 + 7 * f.c2 * (u1 + u2) + 49 * f.c3 * (u1 ^ 2 + u1 * u2 + u2 ^ 2) +
    343 * f.c4 * (u1 ^ 3 + u1 ^ 2 * u2 + u1 * u2 ^ 2 + u2 ^ 3)
  have hg7 : mod5To7 g = mod5To7 f.c1 := by
    dsimp only [g]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    have h7 : (7 : ZMod 7) = 0 := by decide
    have h49 : (49 : ZMod 7) = 0 := by decide
    have h343 : (343 : ZMod 7) = 0 := by decide
    rw [h7, h49, h343]; ring
  have hg_unit : mod5To7 g ≠ 0 := by rwa [hg7]
  have h7d : 7 * (u1 - u2) = 0 := by
    have hinv := zmod5_mul_inv_of_mod7 hg_unit
    calc 7 * (u1 - u2) = (7 * (u1 - u2) * g) * g⁻¹ := by rw [mul_assoc, hinv, mul_one]
      _ = 0 := by rw [hdiff, zero_mul]
  have hdvd : 7 ^ 4 ∣ (u1 - u2).val := by
    have h0 : 7 ^ 5 ∣ 7 * (u1 - u2).val := by
      rw [← ZMod.natCast_eq_zero_iff]; simpa using h7d
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 7)).mp (by simpa [pow_succ'] using h0)
  have hsub0 : mod5To4 (u1 - u2) = 0 := by
    rw [← ZMod.natCast_zmod_val (u1 - u2), map_natCast, ZMod.natCast_eq_zero_iff]; exact hdvd
  exact sub_eq_zero.mp (by rwa [← map_sub])

/-! ## Section 4: Universal `mod5To49` and `mod5To343` Fast Factoring Helpers -/

def mod4To49 : ZMod (7 ^ 4) →+* ZMod (7 ^ 2) :=
  ZMod.castHom (by decide : 7 ^ 2 ∣ 7 ^ 4) (ZMod (7 ^ 2))

def mod4To343 : ZMod (7 ^ 4) →+* ZMod (7 ^ 3) :=
  ZMod.castHom (by decide : 7 ^ 3 ∣ 7 ^ 4) (ZMod (7 ^ 3))

lemma mod4To49_mod5To4 (x : ZMod (7 ^ 5)) : mod4To49 (mod5To4 x) = mod5To49 x := by
  have h : mod4To49.comp mod5To4 = mod5To49 :=
    ZMod.castHom_comp (by decide : 7 ^ 2 ∣ 7 ^ 4) (by decide : 7 ^ 4 ∣ 7 ^ 5)
  exact congrFun (congrArg DFunLike.coe h) x

lemma mod4To343_mod5To4 (x : ZMod (7 ^ 5)) : mod4To343 (mod5To4 x) = mod5To343 x := by
  have h : mod4To343.comp mod5To4 = mod5To343 :=
    ZMod.castHom_comp (by decide : 7 ^ 3 ∣ 7 ^ 4) (by decide : 7 ^ 4 ∣ 7 ^ 5)
  exact congrFun (congrArg DFunLike.coe h) x

lemma mod5To49_lift4 (a : ZMod (7 ^ 4)) : mod5To49 ((a.val : ZMod (7 ^ 5))) = mod4To49 a := by
  rw [map_natCast, ← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_zmod_val]

lemma mod5To343_lift4 (a : ZMod (7 ^ 4)) : mod5To343 ((a.val : ZMod (7 ^ 5))) = mod4To343 a := by
  rw [map_natCast, ← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_zmod_val]

lemma mod5To49_intModSerN4 (s : ModSerN 4) (x : ZMod (7 ^ 5)) :
    mod5To49 (intModSerN4 s x) = 7 * mod5To49 (s.coeff 0) * mod5To49 x := by
  unfold intModSerN4
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have h2 : (8428 : ZMod (7 ^ 2)) = 0 := by decide
  have h3 : (11319 : ZMod (7 ^ 2)) = 0 := by decide
  have h4 : (4802 : ZMod (7 ^ 2)) = 0 := by decide
  rw [h2, h3, h4, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
  rfl

lemma mod5To343_intModSerN4 (s : ModSerN 4) (x : ZMod (7 ^ 5)) :
    mod5To343 (intModSerN4 s x) =
      7 * mod5To343 (s.coeff 0) * mod5To343 x +
      196 * mod5To343 (s.coeff 1) * (mod5To343 x) ^ 2 := by
  unfold intModSerN4
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have h2 : (8428 : ZMod (7 ^ 3)) = 196 := by decide
  have h3 : (11319 : ZMod (7 ^ 3)) = 0 := by decide
  have h4 : (4802 : ZMod (7 ^ 3)) = 0 := by decide
  rw [h2, h3, h4, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  rfl

lemma mod5To49_intModSer5 (s : ModSer5) (x : ZMod (7 ^ 5)) :
    mod5To49 (intModSer5 s x) = 7 * mod5To49 s.c0 * mod5To49 x := by
  unfold intModSer5
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have h2 : (7 : ZMod (7 ^ 2)) * 1204 = 0 := by decide
  have h3 : (7 : ZMod (7 ^ 2)) * 1617 = 0 := by decide
  have h4 : (7 : ZMod (7 ^ 2)) * 686 = 0 := by decide
  linear_combination mod5To49 s.c1 * (mod5To49 x) ^ 2 * h2 + mod5To49 s.c2 * (mod5To49 x) ^ 3 * h3 +
    mod5To49 s.c3 * (mod5To49 x) ^ 4 * h4

lemma mod5To343_intModSer5 (s : ModSer5) (x : ZMod (7 ^ 5)) :
    mod5To343 (intModSer5 s x) =
      7 * mod5To343 s.c0 * mod5To343 x + 196 * mod5To343 s.c1 * (mod5To343 x) ^ 2 := by
  unfold intModSer5
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have h2 : (7 : ZMod (7 ^ 3)) * 1204 = 196 := by decide
  have h3 : (7 : ZMod (7 ^ 3)) * 1617 = 0 := by decide
  have h4 : (7 : ZMod (7 ^ 3)) * 686 = 0 := by decide
  linear_combination mod5To343 s.c1 * (mod5To343 x) ^ 2 * h2 + mod5To343 s.c2 * (mod5To343 x) ^ 3 * h3 +
    mod5To343 s.c3 * (mod5To343 x) ^ 4 * h4

lemma mod5To49_evalInt5 (r : ModSer4) (x : ZMod (7 ^ 5)) :
    mod5To49 (ModSer4.evalInt5 r x) = 7 * mod5To49 r.c0 * mod5To49 x := by
  unfold ModSer4.evalInt5
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have h2 : (8428 : ZMod (7 ^ 2)) = 0 := by decide
  have h3 : (11319 : ZMod (7 ^ 2)) = 0 := by decide
  have h4 : (4802 : ZMod (7 ^ 2)) = 0 := by decide
  rw [h2, h3, h4]; ring

lemma mod5To343_evalInt5 (r : ModSer4) (x : ZMod (7 ^ 5)) :
    mod5To343 (ModSer4.evalInt5 r x) =
      7 * mod5To343 r.c0 * mod5To343 x + 196 * mod5To343 r.c1 * (mod5To343 x) ^ 2 := by
  unfold ModSer4.evalInt5
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have h2 : (8428 : ZMod (7 ^ 3)) = 196 := by decide
  have h3 : (11319 : ZMod (7 ^ 3)) = 0 := by decide
  have h4 : (4802 : ZMod (7 ^ 3)) = 0 := by decide
  rw [h2, h3, h4]; ring

lemma mod5To49_evalDoubleInt5 (B : ModBiv4) (m1 m0 n1 n0 : ZMod (7 ^ 5)) :
    mod5To49 (B.evalDoubleInt5 m1 m0 n1 n0) = 0 := by
  unfold ModBiv4.evalDoubleInt5
  rw [map_sub, mod5To49_evalInt5, mod5To49_evalInt5, map_sub, mod5To49_evalInt5, mod5To49_evalInt5]
  have h72 : (7 : ZMod (7 ^ 2)) * 7 = 0 := by decide
  linear_combination mod5To49 B.r0.c0 * (mod5To49 m1 - mod5To49 m0) * (mod5To49 n1 - mod5To49 n0) * h72

lemma mod5To343_evalDoubleInt5 (B : ModBiv4) (m1 m0 n1 n0 : ZMod (7 ^ 5)) :
    mod5To343 (B.evalDoubleInt5 m1 m0 n1 n0) =
      49 * mod5To343 B.r0.c0 * (mod5To343 m1 - mod5To343 m0) * (mod5To343 n1 - mod5To343 n0) := by
  unfold ModBiv4.evalDoubleInt5
  rw [map_sub, mod5To343_evalInt5, mod5To343_evalInt5,
    map_sub, mod5To343_evalInt5, mod5To343_evalInt5,
    map_sub, mod5To343_evalInt5, mod5To343_evalInt5]
  have h7_196 : (7 : ZMod (7 ^ 3)) * 196 = 0 := by decide
  have h196_196 : (196 : ZMod (7 ^ 3)) * 196 = 0 := by decide
  linear_combination
    mod5To343 B.r0.c1 * ((mod5To343 m1) ^ 2 - (mod5To343 m0) ^ 2) * (mod5To343 n1 - mod5To343 n0) * h7_196 +
    mod5To343 B.r1.c0 * (mod5To343 m1 - mod5To343 m0) * ((mod5To343 n1) ^ 2 - (mod5To343 n0) ^ 2) * h7_196 +
    mod5To343 B.r1.c1 * ((mod5To343 m1) ^ 2 - (mod5To343 m0) ^ 2) * ((mod5To343 n1) ^ 2 - (mod5To343 n0) ^ 2) * h196_196

/-- Pure `ZMod (7^2)` and `ZMod (7^3)` reductions of `globalQ1Disk5` and `globalQ2Disk5`. -/
def aCoordsDisk49 (Q : Disk11) (y : ZMod (7 ^ 2)) : Fin 3 → ZMod (7 ^ 2) :=
  fun j => mod4To49 (aBase4 Q j) +
    ∑ i : Fin 3, (mod5To49 (diskOmega5 Q i).c0 * y +
      1204 * mod5To49 (diskOmega5 Q i).c1 * y ^ 2) * mod4To49 (log7BasisMatDiv7Inv4 i j)

def aCoordsDisk343 (Q : Disk11) (y : ZMod (7 ^ 3)) : Fin 3 → ZMod (7 ^ 3) :=
  fun j => mod4To343 (aBase4 Q j) +
    ∑ i : Fin 3, (mod5To343 (diskOmega5 Q i).c0 * y +
      1204 * mod5To343 (diskOmega5 Q i).c1 * y ^ 2 +
      1617 * mod5To343 (diskOmega5 Q i).c2 * y ^ 3) * mod4To343 (log7BasisMatDiv7Inv4 i j)

def globalQ1Disk49 (Q : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  let a := aCoordsDisk49 Q y
  dotProduct a ((GA1mat.map mod5To49).mulVec a) + dotProduct a ((Gmat.map mod5To49).mulVec (mod5To49 ∘ c1Vec))

def globalQ2Disk49 (Q : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  let a := aCoordsDisk49 Q y
  dotProduct a ((GA2mat.map mod5To49).mulVec a) + dotProduct a ((Gmat.map mod5To49).mulVec (mod5To49 ∘ c2Vec))

def globalQ1Disk343 (Q : Disk11) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  let a := aCoordsDisk343 Q y
  dotProduct a ((GA1mat.map mod5To343).mulVec a) + dotProduct a ((Gmat.map mod5To343).mulVec (mod5To343 ∘ c1Vec))

def globalQ2Disk343 (Q : Disk11) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  let a := aCoordsDisk343 Q y
  dotProduct a ((GA2mat.map mod5To343).mulVec a) + dotProduct a ((Gmat.map mod5To343).mulVec (mod5To343 ∘ c2Vec))

private lemma mod4To49_divSevenIntModSer4 (s : ModSer5) (x : ZMod (7 ^ 5)) :
    mod4To49 (divSevenIntModSer4 s (mod5To4 x)) =
      mod5To49 s.c0 * mod5To49 x + 1204 * mod5To49 s.c1 * (mod5To49 x) ^ 2 := by
  unfold divSevenIntModSer4
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have hc : ∀ a : ZMod (7 ^ 5), mod4To49 (ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4)) a) = mod5To49 a :=
    mod4To49_mod5To4
  have h1617 : (1617 : ZMod (7 ^ 2)) = 0 := by decide
  have h686 : (686 : ZMod (7 ^ 2)) = 0 := by decide
  rw [mod4To49_mod5To4, hc, hc, hc, hc, h1617, h686]; ring

private lemma mod4To343_divSevenIntModSer4 (s : ModSer5) (x : ZMod (7 ^ 5)) :
    mod4To343 (divSevenIntModSer4 s (mod5To4 x)) =
      mod5To343 s.c0 * mod5To343 x + 1204 * mod5To343 s.c1 * (mod5To343 x) ^ 2 +
      1617 * mod5To343 s.c2 * (mod5To343 x) ^ 3 := by
  unfold divSevenIntModSer4
  simp only [map_add, map_mul, map_pow, map_ofNat]
  have hc : ∀ a : ZMod (7 ^ 5), mod4To343 (ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4)) a) = mod5To343 a :=
    mod4To343_mod5To4
  have h686 : (686 : ZMod (7 ^ 3)) = 0 := by decide
  rw [mod4To343_mod5To4, hc, hc, hc, hc, h686]; ring

lemma mod5To49_globalQ1Disk5 (Q : Disk11) (x : ZMod (7 ^ 5)) :
    mod5To49 (globalQ1Disk5 Q x) = globalQ1Disk49 Q (mod5To49 x) := by
  unfold globalQ1Disk5 globalQ1 globalQ1Disk49 aCoordsDisk49 liftVec4To5 aCoordsDisk4 aCoordsTiny4
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, map_add, map_sum, map_mul, mod5To49_lift4,
    mod4To49_divSevenIntModSer4, Matrix.map_apply, Function.comp]

lemma mod5To49_globalQ2Disk5 (Q : Disk11) (x : ZMod (7 ^ 5)) :
    mod5To49 (globalQ2Disk5 Q x) = globalQ2Disk49 Q (mod5To49 x) := by
  unfold globalQ2Disk5 globalQ2 globalQ2Disk49 aCoordsDisk49 liftVec4To5 aCoordsDisk4 aCoordsTiny4
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, map_add, map_sum, map_mul, mod5To49_lift4,
    mod4To49_divSevenIntModSer4, Matrix.map_apply, Function.comp]

lemma mod5To343_globalQ1Disk5 (Q : Disk11) (x : ZMod (7 ^ 5)) :
    mod5To343 (globalQ1Disk5 Q x) = globalQ1Disk343 Q (mod5To343 x) := by
  unfold globalQ1Disk5 globalQ1 globalQ1Disk343 aCoordsDisk343 liftVec4To5 aCoordsDisk4 aCoordsTiny4
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, map_add, map_sum, map_mul, mod5To343_lift4,
    mod4To343_divSevenIntModSer4, Matrix.map_apply, Function.comp]

lemma mod5To343_globalQ2Disk5 (Q : Disk11) (x : ZMod (7 ^ 5)) :
    mod5To343 (globalQ2Disk5 Q x) = globalQ2Disk343 Q (mod5To343 x) := by
  unfold globalQ2Disk5 globalQ2 globalQ2Disk343 aCoordsDisk343 liftVec4To5 aCoordsDisk4 aCoordsTiny4
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, map_add, map_sum, map_mul, mod5To343_lift4,
    mod4To343_divSevenIntModSer4, Matrix.map_apply, Function.comp]

/-- Pure `ZMod (7^2)` and `ZMod (7^3)` reductions of `h7TinyW5`, `h7TinyBaseOffset5`, `h7TinyBaseAlt5`. -/
def h7TinyW49 (k : Fin 3) (Q : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  7 * mod5To49 ((nuWBasis4 k Q).coeff 0) * y +
  ∑ i : Fin 3, mod4To49 (alphaBasis4 k i) * (7 * mod5To49 (diskOmega5 Q i).c0 * y)

def h7TinyW343 (k : Fin 3) (Q : Disk11) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  (7 * mod5To343 ((nuWBasis4 k Q).coeff 0) * y + 196 * mod5To343 ((nuWBasis4 k Q).coeff 1) * y ^ 2) +
  ∑ i : Fin 3, mod4To343 (alphaBasis4 k i) *
    (7 * mod5To343 (diskOmega5 Q i).c0 * y + 196 * mod5To343 (diskOmega5 Q i).c1 * y ^ 2)

lemma mod5To49_h7TinyW5 (k : Fin 3) (Q : Disk11) (x : ZMod (7 ^ 5)) :
    mod5To49 (h7TinyW5 k Q x) = h7TinyW49 k Q (mod5To49 x) := by
  unfold h7TinyW5 h7TinyW49
  simp only [map_add, map_sum, map_mul, mod5To49_lift4, mod5To49_intModSerN4, mod5To49_intModSer5]

lemma mod5To343_h7TinyW5 (k : Fin 3) (Q : Disk11) (x : ZMod (7 ^ 5)) :
    mod5To343 (h7TinyW5 k Q x) = h7TinyW343 k Q (mod5To343 x) := by
  unfold h7TinyW5 h7TinyW343
  simp only [map_add, map_sum, map_mul, mod5To343_lift4, mod5To343_intModSerN4, mod5To343_intModSer5]

def h7TinyBaseAltRat49 (Q B : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  (∑ k : Fin 3, (aRatInt Q k : ZMod (7 ^ 2)) * h7TinyW49 k B y) +
  7 * mod5To49 ((dlogModSerN4_of_N9 (wAltOrd Q B) (wAltOrd_le_four Q B)
    (ofList9 (wAlt9LNum Q B)) (ofList9 (wAlt9LDen Q B))).coeff 0) * y

def h7TinyBaseAltRat343 (Q B : Disk11) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  let d := dlogModSerN4_of_N9 (wAltOrd Q B) (wAltOrd_le_four Q B) (ofList9 (wAlt9LNum Q B)) (ofList9 (wAlt9LDen Q B))
  (∑ k : Fin 3, (aRatInt Q k : ZMod (7 ^ 3)) * h7TinyW343 k B y) +
  (7 * mod5To343 (d.coeff 0) * y + 196 * mod5To343 (d.coeff 1) * y ^ 2)

lemma mod5To49_h7TinyBaseAltRat5 (Q B : Disk11) (x : ZMod (7 ^ 5)) :
    mod5To49 (h7TinyBaseAltRat5 Q B x) = h7TinyBaseAltRat49 Q B (mod5To49 x) := by
  unfold h7TinyBaseAltRat5 h7TinyBaseAltRat49
  simp only [map_add, map_sum, map_mul, map_intCast, mod5To49_h7TinyW5, mod5To49_intModSerN4]

lemma mod5To343_h7TinyBaseAltRat5 (Q B : Disk11) (x : ZMod (7 ^ 5)) :
    mod5To343 (h7TinyBaseAltRat5 Q B x) = h7TinyBaseAltRat343 Q B (mod5To343 x) := by
  unfold h7TinyBaseAltRat5 h7TinyBaseAltRat343
  simp only [map_add, map_sum, map_mul, map_intCast, mod5To343_h7TinyW5, mod5To343_intModSerN4]

def h7TinyBaseOffset49 (B : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  let c := coords9L B; let x := c.1; let yL := c.2.1; let z := c.2.2
  let l1 := add9L (add9L x yL) z
  match B with
  | .P1 =>
    7 * mod5To49 ((dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L (sub9L x yL) z)) (ofList9 l1)).coeff 0) * y -
    2 * h7TinyBaseAltRat49 .P2 .P1 y - h7TinyBaseAltRat49 .P3 .P1 y - h7TinyBaseAltRat49 .P6 .P1 y
  | .P3 =>
    let l0 := add9L yL (scale9L 3 z)
    7 * mod5To49 ((dlogModSerN4_of_N9 0 (by omega) (ofList9 (mul9L z l1)) (ofList9 (mul9L l0 l0))).coeff 0) * y -
    h7TinyBaseAltRat49 .P1 .P3 y - h7TinyBaseAltRat49 .P2 .P3 y
  | _ =>
    if B = .P4 ∨ B = .P5 then
      7 * mod5To49 ((dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L (sub9L x yL) z)) (ofList9 l1)).coeff 0) * y -
      2 * h7TinyBaseAltRat49 .P2 B y - h7TinyBaseAltRat49 .P3 B y - h7TinyBaseAltRat49 .P6 B y
    else
      7 * mod5To49 ((dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L x z)) (ofList9 l1)).coeff 0) * y -
      h7TinyBaseAltRat49 .P1 B y - h7TinyBaseAltRat49 .P3 B y - h7TinyBaseAltRat49 .P4 B y - h7TinyBaseAltRat49 .P5 B y

def h7TinyBaseOffset343 (B : Disk11) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  let c := coords9L B; let x := c.1; let yL := c.2.1; let z := c.2.2
  let l1 := add9L (add9L x yL) z
  match B with
  | .P1 =>
    let d := dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L (sub9L x yL) z)) (ofList9 l1)
    (7 * mod5To343 (d.coeff 0) * y + 196 * mod5To343 (d.coeff 1) * y ^ 2) -
    2 * h7TinyBaseAltRat343 .P2 .P1 y - h7TinyBaseAltRat343 .P3 .P1 y - h7TinyBaseAltRat343 .P6 .P1 y
  | .P3 =>
    let l0 := add9L yL (scale9L 3 z)
    let d := dlogModSerN4_of_N9 0 (by omega) (ofList9 (mul9L z l1)) (ofList9 (mul9L l0 l0))
    (7 * mod5To343 (d.coeff 0) * y + 196 * mod5To343 (d.coeff 1) * y ^ 2) -
    h7TinyBaseAltRat343 .P1 .P3 y - h7TinyBaseAltRat343 .P2 .P3 y
  | _ =>
    if B = .P4 ∨ B = .P5 then
      let d := dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L (sub9L x yL) z)) (ofList9 l1)
      (7 * mod5To343 (d.coeff 0) * y + 196 * mod5To343 (d.coeff 1) * y ^ 2) -
      2 * h7TinyBaseAltRat343 .P2 B y - h7TinyBaseAltRat343 .P3 B y - h7TinyBaseAltRat343 .P6 B y
    else
      let d := dlogModSerN4_of_N9 0 (by omega) (ofList9 (sub9L x z)) (ofList9 l1)
      (7 * mod5To343 (d.coeff 0) * y + 196 * mod5To343 (d.coeff 1) * y ^ 2) -
      h7TinyBaseAltRat343 .P1 B y - h7TinyBaseAltRat343 .P3 B y - h7TinyBaseAltRat343 .P4 B y - h7TinyBaseAltRat343 .P5 B y

lemma mod5To49_h7TinyBaseOffset5 (B : Disk11) (x : ZMod (7 ^ 5)) :
    mod5To49 (h7TinyBaseOffset5 B x) = h7TinyBaseOffset49 B (mod5To49 x) := by
  cases B <;>
    simp only [h7TinyBaseOffset5, h7TinyBaseOffset49, apply_ite mod5To49,
      map_sub, map_mul, map_ofNat, mod5To49_intModSerN4, mod5To49_h7TinyBaseAltRat5]

lemma mod5To343_h7TinyBaseOffset5 (B : Disk11) (x : ZMod (7 ^ 5)) :
    mod5To343 (h7TinyBaseOffset5 B x) = h7TinyBaseOffset343 B (mod5To343 x) := by
  cases B <;>
    simp only [h7TinyBaseOffset5, h7TinyBaseOffset343, apply_ite mod5To343,
      map_sub, map_mul, map_ofNat, mod5To343_intModSerN4, mod5To343_h7TinyBaseAltRat5]

def h7TinyBaseAlt49 (Q B : Disk11) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  match Q with
  | .P0 | .P1 | .P2 | .P3 | .P4 | .P5 | .P6 => h7TinyBaseAltRat49 Q B y
  | .V0 | .V1 | .V2 | .V3 =>
    let idx := vacComboFor Q B
    let sL := ∑ i : Fin 6, if vacComboLC idx i = 0 then 0 else
      (vacComboLC idx i : ZMod (7 ^ 2)) *
        (7 * mod5To49 ((dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B)
          (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))).coeff 0) * y)
    let sR := ∑ r : Fin 7, if vacComboRC idx r = 0 then 0 else
      (vacComboRC idx r : ZMod (7 ^ 2)) * h7TinyBaseAltRat49 (ratDisk r) B y
    let sO := (vacComboOff idx : ZMod (7 ^ 2)) * h7TinyBaseOffset49 B y
    mod5To49 (vacComboInv5 idx) * (sL - sR - sO)

def h7TinyBaseAlt343 (Q B : Disk11) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  match Q with
  | .P0 | .P1 | .P2 | .P3 | .P4 | .P5 | .P6 => h7TinyBaseAltRat343 Q B y
  | .V0 | .V1 | .V2 | .V3 =>
    let idx := vacComboFor Q B
    let sL := ∑ i : Fin 6, if vacComboLC idx i = 0 then 0 else
      let d := dlogModSerN4_of_N9 (vacLineOrd i B) (vacLineOrd_le_four i B)
        (ofList9 (vacLineNum9L i B)) (ofList9 (vacLineDen9L i B))
      (vacComboLC idx i : ZMod (7 ^ 3)) *
        (7 * mod5To343 (d.coeff 0) * y + 196 * mod5To343 (d.coeff 1) * y ^ 2)
    let sR := ∑ r : Fin 7, if vacComboRC idx r = 0 then 0 else
      (vacComboRC idx r : ZMod (7 ^ 3)) * h7TinyBaseAltRat343 (ratDisk r) B y
    let sO := (vacComboOff idx : ZMod (7 ^ 3)) * h7TinyBaseOffset343 B y
    let sT := ∑ t : Fin 10, if vacComboTC idx t = 0 then 0 else
      (vacComboTC idx t : ZMod (7 ^ 3)) *
        (49 * mod5To343 (bidiffMod4 B (vacTinyDisk t)).r0.c0 * y * (vacTinyM4Nat t : ZMod (7 ^ 3)))
    mod5To343 (vacComboInv5 idx) * (sL - sR - sO - sT)

lemma mod5To49_h7TinyBaseAlt5 (Q B : Disk11) (x : ZMod (7 ^ 5)) :
    mod5To49 (h7TinyBaseAlt5 Q B x) = h7TinyBaseAlt49 Q B (mod5To49 x) := by
  cases Q with
  | P0 | P1 | P2 | P3 | P4 | P5 | P6 => exact mod5To49_h7TinyBaseAltRat5 _ B x
  | V0 | V1 | V2 | V3 =>
    unfold h7TinyBaseAlt5 h7TinyBaseAlt49; dsimp only
    simp only [map_mul, map_sub, map_sum, apply_ite mod5To49, map_zero, map_intCast,
      mod5To49_intModSerN4, mod5To49_h7TinyBaseAltRat5, mod5To49_h7TinyBaseOffset5,
      mod5To49_evalDoubleInt5, mul_zero, ite_self, Finset.sum_const_zero, sub_zero]

lemma mod5To343_h7TinyBaseAlt5 (Q B : Disk11) (x : ZMod (7 ^ 5)) :
    mod5To343 (h7TinyBaseAlt5 Q B x) = h7TinyBaseAlt343 Q B (mod5To343 x) := by
  cases Q with
  | P0 | P1 | P2 | P3 | P4 | P5 | P6 => exact mod5To343_h7TinyBaseAltRat5 _ B x
  | V0 | V1 | V2 | V3 =>
    unfold h7TinyBaseAlt5 h7TinyBaseAlt343; dsimp only
    simp only [map_mul, map_sub, map_sum, apply_ite mod5To343, map_zero, map_intCast, map_natCast,
      mod5To343_intModSerN4, mod5To343_h7TinyBaseAltRat5, mod5To343_h7TinyBaseOffset5,
      mod5To343_evalDoubleInt5, sub_zero]

def henselM49 (m4 : ℕ) (s5 : ModSer5) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  (m4 : ZMod (7 ^ 2)) + y * (mod5To49 s5.c1 + 7 * mod5To49 s5.c2 * y)

def henselM343 (m4 : ℕ) (s5 : ModSer5) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  (m4 : ZMod (7 ^ 3)) + y * (mod5To343 s5.c1 + 7 * mod5To343 s5.c2 * y + 49 * mod5To343 s5.c3 * y ^ 2)

lemma mod5To49_henselM5 (m4 : ℕ) (s5 : ModSer5) (x : ZMod (7 ^ 5)) :
    mod5To49 (henselM5 m4 s5 x) = henselM49 m4 s5 (mod5To49 x) := by
  unfold henselM5 henselM49
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat]
  have h49 : (49 : ZMod (7 ^ 2)) = 0 := by decide
  have h343 : (343 : ZMod (7 ^ 2)) = 0 := by decide
  rw [h49, h343]; ring

lemma mod5To343_henselM5 (m4 : ℕ) (s5 : ModSer5) (x : ZMod (7 ^ 5)) :
    mod5To343 (henselM5 m4 s5 x) = henselM343 m4 s5 (mod5To343 x) := by
  unfold henselM5 henselM343
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat]
  have h343 : (343 : ZMod (7 ^ 3)) = 0 := by decide
  rw [h343]; ring

/-- Pure `ZMod (7^2)` and `ZMod (7^3)` reductions of `log7 (evalPS (7m) p / evalPS (7m) q)` for unit `p, q`. -/
def log7UnitDiv49 (p5 q5 : ModSer5) (y : ZMod (7 ^ 2)) : ZMod (7 ^ 2) :=
  let d := dlogModSerN4_of_N9 0 (by omega)
    (ofList9 [p5.c0.val, p5.c1.val, p5.c2.val, p5.c3.val, p5.c4.val])
    (ofList9 [q5.c0.val, q5.c1.val, q5.c2.val, q5.c3.val, q5.c4.val])
  mod5To49 (log7Mod5 (p5.c0 * q5.c0⁻¹)) + 7 * mod5To49 (d.coeff 0) * y

def log7UnitDiv343 (p5 q5 : ModSer5) (y : ZMod (7 ^ 3)) : ZMod (7 ^ 3) :=
  let d := dlogModSerN4_of_N9 0 (by omega)
    (ofList9 [p5.c0.val, p5.c1.val, p5.c2.val, p5.c3.val, p5.c4.val])
    (ofList9 [q5.c0.val, q5.c1.val, q5.c2.val, q5.c3.val, q5.c4.val])
  mod5To343 (log7Mod5 (p5.c0 * q5.c0⁻¹)) +
    (7 * mod5To343 (d.coeff 0) * y + 196 * mod5To343 (d.coeff 1) * y ^ 2)

theorem toZModPow5_log7_evalPS_unit_div (p q : PowerSeries ℤ_[7])
    (p5 q5 : ModSer5) (hp5 : toModSer5 p = p5) (hq5 : toModSer5 q = q5)
    (hp : PadicInt.toZMod (PowerSeries.constantCoeff p) ≠ 0)
    (hq : PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0) (m : ℤ_[7]) :
    PadicInt.toZModPow 5 (log7 ((evalPS (7 * m) (dvd_mul_right 7 m) p : ℚ_[7]) /
      (evalPS (7 * m) (dvd_mul_right 7 m) q : ℚ_[7]))) =
    log7Mod5 (p5.c0 * q5.c0⁻¹) +
      intModSerN4 (dlogModSerN4_of_N9 0 (by omega)
        (ofList9 [p5.c0.val, p5.c1.val, p5.c2.val, p5.c3.val, p5.c4.val])
        (ofList9 [q5.c0.val, q5.c1.val, q5.c2.val, q5.c3.val, q5.c4.val])) (PadicInt.toZModPow 5 m) := by
  rw [log7_evalPS_unit_div_eq_intPS p q hp hq m, map_add]
  have hev0 : ∀ f : PowerSeries ℤ_[7], evalPS 0 (dvd_zero 7) f = PowerSeries.constantCoeff f := fun f => by
    change evalPSFun 0 f = _; exact evalPSFun_zero_arg f
  congr 1
  · rw [hev0, hev0, toZModPow5_log7_div_Z7 _ _ hp hq]
    have hpc : PadicInt.toZModPow 5 (PowerSeries.constantCoeff p) = p5.c0 := by
      rw [← hp5, ← PowerSeries.coeff_zero_eq_constantCoeff]; rfl
    have hqc : PadicInt.toZModPow 5 (PowerSeries.constantCoeff q) = q5.c0 := by
      rw [← hq5, ← PowerSeries.coeff_zero_eq_constantCoeff]; rfl
    rw [hpc, hqc]
  · rw [toZModPow5_intPS_eq_intModSerN4]
    congr 1
    have hd := toModSerN4_dlog_divXPowPS 0 (by omega) p q (fun _ h => by omega) (fun _ h => by omega)
      (by rwa [PowerSeries.coeff_zero_eq_constantCoeff]) (by rwa [PowerSeries.coeff_zero_eq_constantCoeff])
    have hdiv0 : ∀ f : PowerSeries ℤ_[7], divXPowPS 0 f (fun _ h => by omega) = f := fun f => by
      apply PowerSeries.ext; intro n; rw [coeff_divXPowPS, add_zero]
    have hinv_congr : ∀ {f g : PowerSeries ℤ_[7]} (_ : f = g)
        (hf : PadicInt.toZMod (PowerSeries.constantCoeff f) ≠ 0)
        (hg : PadicInt.toZMod (PowerSeries.constantCoeff g) ≠ 0),
        invUnitPS f hf = invUnitPS g hg := by rintro f _ rfl hf hg; rfl
    dsimp only at hd
    have h5eq : ∀ (f : PowerSeries ℤ_[7]) (f5 : ModSer5), toModSer5 f = f5 →
        modSerN9_shift 0 (by omega) (toModSerN 9 f) =
        modSerN9_shift 0 (by omega) (ofList9 [f5.c0.val, f5.c1.val, f5.c2.val, f5.c3.val, f5.c4.val]) := by
      intro f f5 hf5; apply ModSerN.ext; funext i
      fin_cases i <;>
        (change PadicInt.toZModPow 5 (PowerSeries.coeff _ f) = _; rw [← hf5];
         simp [toModSer5, ofList9, modSerN9_shift])
    have harg : derivPS p * invUnitPS p hp - derivPS q * invUnitPS q hq =
        derivPS (divXPowPS 0 p (fun _ h => by omega)) *
          invUnitPS (divXPowPS 0 p (fun _ h => by omega)) (by rw [hdiv0]; exact hp) -
        derivPS (divXPowPS 0 q (fun _ h => by omega)) *
          invUnitPS (divXPowPS 0 q (fun _ h => by omega)) (by rw [hdiv0]; exact hq) :=
      congrArg₂ (· - ·)
        (congrArg₂ (· * ·) (congrArg derivPS (hdiv0 p).symm) (hinv_congr (hdiv0 p).symm hp _))
        (congrArg₂ (· * ·) (congrArg derivPS (hdiv0 q).symm) (hinv_congr (hdiv0 q).symm hq _))
    calc toModSerN 4 (derivPS p * invUnitPS p hp - derivPS q * invUnitPS q hq)
        = toModSerN 4 (derivPS (divXPowPS 0 p (fun _ h => by omega)) *
            invUnitPS (divXPowPS 0 p (fun _ h => by omega)) (by rw [hdiv0]; exact hp) -
            derivPS (divXPowPS 0 q (fun _ h => by omega)) *
            invUnitPS (divXPowPS 0 q (fun _ h => by omega)) (by rw [hdiv0]; exact hq)) := by rw [harg]
      _ = dlogModSerN4_of_N9 0 (by omega) (toModSerN 9 p) (toModSerN 9 q) := hd
      _ = dlogModSerN4_of_N9 0 (by omega)
            (ofList9 [p5.c0.val, p5.c1.val, p5.c2.val, p5.c3.val, p5.c4.val])
            (ofList9 [q5.c0.val, q5.c1.val, q5.c2.val, q5.c3.val, q5.c4.val]) := by
          unfold dlogModSerN4_of_N9; rw [h5eq p p5 hp5, h5eq q q5 hq5]

end BdmtvSplitCartan13.Stage4

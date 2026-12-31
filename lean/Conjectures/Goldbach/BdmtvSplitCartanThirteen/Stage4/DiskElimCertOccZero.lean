import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertOccShared
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterResidual

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Zero-Away-Height `c 0 = 0` Engine for Occupied Disks `P1..P6`

Provides the shared `m = 0` constant-term cancellation machinery for all 6 nontrivial
occupied disks `P1, P2, P3, P4, P5, P6` (without modifying `DiskElimBaseHeights.lean`):
1. Zero-away rational-point global height identities `trueGlobalQ2_P1..P3,P5,P6_eq` and `trueGlobalQ1_P4_eq`.
2. Missing `QcSeries` tiny building blocks (`qcSeries_tiny_baseOffset_zero`, `qcSeries_tiny_baseAlt_zero`,
   `qcSeries_tiny_tinyDiv1_const`) all with `c 0 = 0`.
3. Multiplicative Laurent leading-term calculus `HasLeadAt Q u ord c` + `h7LocQ7_baseDiv0_divFunc_of_hasLeadAt`.
4. General-degree `pt_le_divHom_truncN_d` + `TruncSerQ` coords for `P3 (N=3)` and `P4 (N=5)` +
   mapped `ℚ_[7]` divisor identities for `Z, Y^2 - XZ, X - Z, X - Y - Z`, plus `divHom_v3_ord_ge_two_of_decomp`.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

/-! ## Section 6: Universal `QcSeries` Building Blocks & Direct Occupied Elimination -/

/-- Direct mod-49 occupied-disk elimination (no explicit `a0, a1, a2` polynomial needed!). -/
theorem occupied_elim_direct_mod49 (f1 f2 g : ℤ_[7] → ℤ_[7])
    (S : QcSeries g) (hc0 : S.c 0 = 0)
    (huse : ∀ m : ℤ_[7], m ≠ 0 → f1 m = 0 ∧ f2 m = 0 → g m = 0)
    (P1 P2 : ZMod (7 ^ 2) → ZMod (7 ^ 2))
    (hf1 : ∀ m : ℤ_[7], m ≠ 0 → f1 m = 0 → P1 (mod5To49 (PadicInt.toZModPow 5 m)) = 0)
    (hf2 : ∀ m : ℤ_[7], m ≠ 0 → f2 m = 0 → P2 (mod5To49 (PadicInt.toZModPow 5 m)) = 0)
    (huniq : ∀ y : ZMod (7 ^ 2), P1 y = 0 ∧ P2 y = 0 → mod49To7 y = 0)
    (g1 : ZMod (7 ^ 2)) (hg1 : mod49To7 g1 ≠ 0)
    (hgdiff : PadicInt.toZModPow 2 (g 1) - PadicInt.toZModPow 2 (g (-1)) = 7 * (2 * g1))
    (m : ℤ_[7]) (hm : m ≠ 0) (h12 : f1 m = 0 ∧ f2 m = 0) : False := by
  have hm7 : (7 : ℤ_[7]) ∣ m := (toZMod_eq_zero_iff_dvd_seven m).mp (by
    rw [← mod49To7_toZModPow2, ← mod5To49_toZModPow5]
    exact huniq _ ⟨hf1 m hm h12.1, hf2 m hm h12.2⟩)
  have hc1_norm : ‖S.c 1‖ = (7 : ℝ)⁻¹ := S.norm_c1_eq_inv_seven_of_mod49 hc0 g1 hg1 hgdiff
  exact hm (occupied_disk_no_nonzero_multiple_of_seven S.c m (S.hsumm m) hc0 hc1_norm S.hdvd2 hm7
    (S.heq m ▸ huse m hm h12))

/-- Direct mod-343 occupied-disk elimination (`P5, P6`). -/
theorem occupied_elim_direct_mod343 (f1 f2 g : ℤ_[7] → ℤ_[7])
    (S : QcSeries g) (hc0 : S.c 0 = 0)
    (huse : ∀ m : ℤ_[7], m ≠ 0 → f1 m = 0 ∧ f2 m = 0 → g m = 0)
    (P1 P2 : ZMod (7 ^ 3) → ZMod (7 ^ 3))
    (hf1 : ∀ m : ℤ_[7], m ≠ 0 → f1 m = 0 → P1 (mod5To343 (PadicInt.toZModPow 5 m)) = 0)
    (hf2 : ∀ m : ℤ_[7], m ≠ 0 → f2 m = 0 → P2 (mod5To343 (PadicInt.toZModPow 5 m)) = 0)
    (huniq : ∀ y : ZMod (7 ^ 3), P1 y = 0 ∧ P2 y = 0 → mod49To7 (mod343To49 y) = 0)
    (g1 : ZMod (7 ^ 2)) (hg1 : mod49To7 g1 ≠ 0)
    (hgdiff : PadicInt.toZModPow 2 (g 1) - PadicInt.toZModPow 2 (g (-1)) = 7 * (2 * g1))
    (m : ℤ_[7]) (hm : m ≠ 0) (h12 : f1 m = 0 ∧ f2 m = 0) : False := by
  have hm7 : (7 : ℤ_[7]) ∣ m := (toZMod_eq_zero_iff_dvd_seven m).mp (by
    rw [← mod49To7_toZModPow2, ← mod343To49_toZModPow3, ← mod5To343_toZModPow5]
    exact huniq _ ⟨hf1 m hm h12.1, hf2 m hm h12.2⟩)
  have hc1_norm : ‖S.c 1‖ = (7 : ℝ)⁻¹ := S.norm_c1_eq_inv_seven_of_mod49 hc0 g1 hg1 hgdiff
  exact hm (occupied_disk_no_nonzero_multiple_of_seven S.c m (S.hsumm m) hc0 hc1_norm S.hdvd2 hm7
    (S.heq m ▸ huse m hm h12))

/-- `m ↦ h7LocQ7 ⟨tinyDiv [(Q, m, 0)], _⟩ (WBasisQ7 k)` as a `QcSeries` with `c 0 = 0`! -/
noncomputable def qcSeries_tiny_WBasis (k : Fin 3) (Q : Disk11) :
    QcSeries (fun m => h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ (WBasisQ7 k)) :=
  ((QcSeries.ofIntPS (nuWBasisPS k Q)).add
    (QcSeries.fin3Sum (fun i m => alphaBasis k i * intOmega Q i m) fun i =>
      ((QcSeries.ofIntPS ((diskSpec Q).omegaPullPS i)).smulZ7 (alphaBasis k i)).cast (by
        funext m; simp [intOmega]))).cast
    (by funext m; exact (h7LocQ7_tiny_WBasis_all k Q m).symm)

lemma qcSeries_tiny_WBasis_c0 (k : Fin 3) (Q : Disk11) : (qcSeries_tiny_WBasis k Q).c 0 = 0 := by
  rw [QcSeries.c0_eq_eval_zero]
  have hz : (⟨tinyDiv [(Q, (0 : ℤ_[7]), 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 := by
    apply Subtype.ext; change tinyDiv _ = 0; simp [tinyDiv]
  rw [hz, h7LocQ7_zero_left]

/-- `m ↦ h7LocQ7 (ptDiv0Q7 Q m) ⟨tinyDiv [(B, m0 + m * sTilde(7m), m0)], _⟩` as a `QcSeries` with `c 0 = 0`! -/
noncomputable def qcSeries_ptDiv0_tinyDiv1_shifted (Q B : Disk11) (hBQ : B ≠ Q) (hB0 : B ≠ .P0)
    (m0 : ℤ_[7]) (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    let sTilde := divXPowPS 1 s (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rwa [PowerSeries.coeff_zero_eq_constantCoeff])
    QcSeries (fun m => h7LocQ7 (ptDiv0Q7 Q m)
      ⟨tinyDiv [(B, m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde, m0)], degDiv_tinyDiv _⟩) :=
  let sTilde := divXPowPS 1 s (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rwa [PowerSeries.coeff_zero_eq_constantCoeff])
  (((qcSeries_tiny_baseAlt Q B hBQ m0 s hs).sub (qcSeries_tiny_baseAlt .P0 B hB0 m0 s hs)).add
    (QcSeries.ofPairThirdKindShifted B Q hBQ.symm m0 s hs)).cast (by
    classical
    funext m
    set mB := m0 + m * evalPS (7 * m) (dvd_mul_right 7 m) sTilde
    have hd_base : Disjoint (baseDiv0Q7 Q).1.support (tinyDiv [(B, mB, m0)]).support := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      have h1 : v = Stage2.ptPlace (diskParamPt Q 0) ∨ v = Stage2.ptPlace (diskParamPt .P0 0) := by
        rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with a | b
        · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
        · rw [← ptPlace_diskParamPt_inf .P0] at b
          exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
      simp only [tinyDiv, add_zero] at hv2
      have h2 : v = Stage2.ptPlace (diskParamPt B mB) ∨ v = Stage2.ptPlace (diskParamPt B m0) := by
        rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with a | b
        · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
        · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
      rcases h1 with rfl | rfl <;> rcases h2 with he | he <;>
        first | exact hBQ (ptPlace_diskParamPt_inj he).1.symm | exact hB0 (ptPlace_diskParamPt_inj he).1.symm
    have hd_tiny : Disjoint (tinyDiv [(Q, m, 0)]).support (tinyDiv [(B, mB, m0)]).support := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [tinyDiv, add_zero] at hv1 hv2
      have h1 : v = Stage2.ptPlace (diskParamPt Q m) ∨ v = Stage2.ptPlace (diskParamPt Q 0) := by
        rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with a | b
        · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
        · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
      have h2 : v = Stage2.ptPlace (diskParamPt B mB) ∨ v = Stage2.ptPlace (diskParamPt B m0) := by
        rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with a | b
        · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
        · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
      rcases h1 with rfl | rfl <;> rcases h2 with he | he <;> exact hBQ (ptPlace_diskParamPt_inj he).1.symm
    have hbase_diff : baseDiv0Q7 Q = baseAltQ7 Q - baseAltQ7 .P0 := by
      have h := baseAltQ7_sub_baseDiv0Q7 Q; rw [divFunc_uL0DivL1_eq] at h
      exact eq_sub_of_add_eq (by rw [← h]; abel)
    rw [ptDiv0Q7_eq_base_add_tiny, h7LocQ7_add_left hd_base hd_tiny]
    congr 1
    · let tB : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(B, mB, m0)], degDiv_tinyDiv _⟩
      have hdQ' : Disjoint tB.1.support (baseAltQ7 Q).1.support := disjoint_tinyDiv1_baseAltQ7 B Q hBQ mB m0
      have hd0' : Disjoint tB.1.support (baseAltQ7 .P0).1.support := disjoint_tinyDiv1_baseAltQ7 B .P0 hB0 mB m0
      change h7LocQ7 tB (baseAltQ7 Q) - h7LocQ7 tB (baseAltQ7 .P0) = h7LocQ7 (baseDiv0Q7 Q) tB
      rw [hbase_diff, h7LocQ7_symm (baseAltQ7 Q - baseAltQ7 .P0) tB, h7LocQ7_sub_right hdQ' hd0']
    · rw [h7LocQ7_symm, h7LocQ7_tiny_disk B mB m0 Q hBQ.symm m 0])

lemma qcSeries_ptDiv0_tinyDiv1_shifted_c0 (Q B : Disk11) (hBQ : B ≠ Q) (hB0 : B ≠ .P0)
    (m0 : ℤ_[7]) (s : PowerSeries ℤ_[7]) (hs : PowerSeries.constantCoeff s = 0) :
    (qcSeries_ptDiv0_tinyDiv1_shifted Q B hBQ hB0 m0 s hs).c 0 = 0 := by
  rw [QcSeries.c0_eq_eval_zero]
  have hz : (⟨tinyDiv [(B, m0 + 0 * evalPS (7 * 0) (dvd_mul_right 7 0)
      (divXPowPS 1 s (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rwa [PowerSeries.coeff_zero_eq_constantCoeff])), m0)],
      degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 := by
    apply Subtype.ext; change tinyDiv _ = 0; simp [tinyDiv]
  rw [hz, h7LocQ7_symm, h7LocQ7_zero_left]

/-- For `P0`: `m ↦ h7LocQ7 (ptDiv0Q7 .P0 m) ⟨tinyDiv [(B, m0, 0)], _⟩` as a `QcSeries` with `c 0 = 0`! -/
noncomputable def qcSeries_tinyP0_tinyDiv1_const (B : Disk11) (hB0 : B ≠ .P0) (m0 : ℤ_[7]) :
    QcSeries (fun m => h7LocQ7 (ptDiv0Q7 .P0 m) ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩) :=
  let gRow : PowerSeries ℤ_[7] :=
    PowerSeries.mk fun i =>
      intPS (PowerSeries.mk fun j => bidiffCoeff .P0 B hB0 i j) m0 -
      intPS (PowerSeries.mk fun j => bidiffCoeff .P0 B hB0 i j) 0
  (QcSeries.ofIntPS gRow).cast (by
    funext m
    have hP0 : ptDiv0Q7 .P0 m = ⟨tinyDiv [(.P0, m, 0)], degDiv_tinyDiv _⟩ := by
      apply Subtype.ext
      have hp0 : Stage2.ptPlace (diskParamPt .P0 0) = Stage2.Place.inf .P0 := ptPlace_diskParamPt_inf .P0
      change Finsupp.single (Stage2.ptPlace (diskParamPt .P0 m)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1 =
        Finsupp.single (Stage2.ptPlace (diskParamPt .P0 m)) 1 - Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 + 0
      rw [hp0, add_zero]
    rw [hP0, h7LocQ7_tiny_disk .P0 m 0 B hB0 m0 0, pairThirdKindAll_eq_doubleIntBidiff]
    change intPS gRow m = intPS gRow m - intPS gRow 0
    rw [intPS_zero, sub_zero])

lemma qcSeries_tinyP0_tinyDiv1_const_c0 (B : Disk11) (hB0 : B ≠ .P0) (m0 : ℤ_[7]) :
    (qcSeries_tinyP0_tinyDiv1_const B hB0 m0).c 0 = 0 := by
  rw [QcSeries.c0_eq_eval_zero]
  have hz : ptDiv0Q7 .P0 0 = 0 := by
    apply Subtype.ext
    have hp0 : Stage2.ptPlace (diskParamPt .P0 0) = Stage2.Place.inf .P0 := ptPlace_diskParamPt_inf .P0
    change Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1 = 0
    rw [hp0, sub_self]
  rw [hz, h7LocQ7_zero_left]

/-- `m ↦ trueGlobalQ1 (aCoords (Q(m))) - trueGlobalQ1 (aCoords (Q(0)))` as a `QcSeries` with `c 0 = 0`! -/
noncomputable def qcSeries_trueGlobalQ1_sub_base (Q : Disk11) :
    QcSeries (fun m => trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q m))) -
      trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q 0)))) :=
  (qcSeries_trueGlobalQ1 Q).sub (QcSeries.const (trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q 0)))))

lemma qcSeries_trueGlobalQ1_sub_base_c0 (Q : Disk11) :
    (qcSeries_trueGlobalQ1_sub_base Q).c 0 = 0 := by
  rw [QcSeries.c0_eq_eval_zero, sub_self]

/-- `m ↦ trueGlobalQ2 (aCoords (Q(m))) - trueGlobalQ2 (aCoords (Q(0)))` as a `QcSeries` with `c 0 = 0`! -/
noncomputable def qcSeries_trueGlobalQ2_sub_base (Q : Disk11) :
    QcSeries (fun m => trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q m))) -
      trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q 0)))) :=
  (qcSeries_trueGlobalQ2 Q).sub (QcSeries.const (trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt Q 0)))))

lemma qcSeries_trueGlobalQ2_sub_base_c0 (Q : Disk11) :
    (qcSeries_trueGlobalQ2_sub_base Q).c 0 = 0 := by
  rw [QcSeries.c0_eq_eval_zero, sub_self]

lemma log7_neg_one_eq_zero : log7 (-1 : ℚ_[7]) = 0 := by
  have h2 := log7_mul (by norm_num : (-1 : ℚ_[7]) ≠ 0) (by norm_num : (-1 : ℚ_[7]) ≠ 0)
  rw [show (-1 : ℚ_[7]) * (-1) = 1 by ring, log7_one] at h2
  have h2ne : (2 : ℤ_[7]) ≠ 0 := fun h0 => by
    have := congrArg (algebraMap ℤ_[7] ℚ_[7]) h0; norm_num at this
  exact mul_left_cancel₀ h2ne (by linear_combination h2.symm)

/-! ## Section 1: Zero-Away-Height Rational-Point Global Heights (`P1..P6`) -/

private lemma pt_coords_P0_occ : ∃ hne hQ, P0_pt ℚ = mkPt ((1 : ℤ) : ℚ) ((0 : ℤ) : ℚ) ((0 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P0_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩
private lemma pt_coords_P1_occ : ∃ hne hQ, P1_pt ℚ = mkPt ((0 : ℤ) : ℚ) ((1 : ℤ) : ℚ) ((0 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P1_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩
private lemma pt_coords_P2_occ : ∃ hne hQ, P2_pt ℚ = mkPt ((1 : ℤ) : ℚ) ((1 : ℤ) : ℚ) ((0 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P2_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩
private lemma pt_coords_P3_occ : ∃ hne hQ, P3_pt ℚ = mkPt ((1 : ℤ) : ℚ) ((0 : ℤ) : ℚ) ((1 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P3_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩
private lemma pt_coords_P4_occ : ∃ hne hQ, P4_pt ℚ = mkPt ((1 : ℤ) : ℚ) ((1 : ℤ) : ℚ) ((1 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P4_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩
private lemma pt_coords_P5_occ : ∃ hne hQ, P5_pt ℚ = mkPt ((1 : ℤ) : ℚ) ((-1 : ℤ) : ℚ) ((1 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P5_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩
private lemma pt_coords_P6_occ : ∃ hne hQ, P6_pt ℚ = mkPt ((5 : ℤ) : ℚ) ((3 : ℤ) : ℚ) ((2 : ℤ) : ℚ) hne hQ :=
  ⟨by norm_num, by unfold qfPoly; norm_num, by rw [P6_pt, mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩⟩

private lemma jEmb_P0_occ : jEmb (P0_pt ℚ) = 0 := by
  show mkPic0 (Finsupp.single (ptPlace (P0_pt ℚ)) 1 - Finsupp.single (Place.inf .P0) 1) _ =
    mkPic0 0 (map_zero degDiv)
  congr 1; rw [ptPlace_P0, sub_self]

private lemma certLineZ_ne_zero_occ : certLineZ_V1 ≠ 0 := fun h0 => by
  have h := evalV_linFormV1 (0 : ℚ) 0 1 1 0 1 (by unfold qfPoly; ring)
  change evalV 1 certLineZ_V1 1 0 1 = _ at h; rw [h0, evalV_zero] at h; norm_num at h

private lemma certLineXmZ_ne_zero_occ : certLineXmZ_V1 ≠ 0 := fun h0 => by
  have h := evalV_linFormV1 (1 : ℚ) 0 (-1) 1 0 0 (by unfold qfPoly; ring)
  change evalV 1 certLineXmZ_V1 1 0 0 = _ at h; rw [h0, evalV_zero] at h; norm_num at h

private lemma certLineXmYmZ_ne_zero_occ : certLineXmYmZ_V1 ≠ 0 := fun h0 => by
  have h := evalV_linFormV1 (1 : ℚ) (-1) (-1) 1 0 0 (by unfold qfPoly; ring)
  change evalV 1 certLineXmYmZ_V1 1 0 0 = _ at h; rw [h0, evalV_zero] at h; norm_num at h

private lemma certConicY2mXZ_ne_zero_occ : certConicY2mXZ_V2 ≠ 0 := fun h0 => by
  have h := evalV_certConicY2mXZ 0 1 0 (by unfold qfPoly; ring)
  rw [h0, evalV_zero] at h; norm_num at h

private lemma zmod3_thirteen_ne : (13 : ZMod 3) ≠ 0 := by decide
private lemma zmod2_thirteen_ne : (13 : ZMod 2) ≠ 0 := by decide
private lemma zmod3_5_ne : (5 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_2_ne : (2 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_5_eq : (5 : ZMod 3) = 2 * 1 := by decide
private lemma zmod3_3_eq : (3 : ZMod 3) = 2 * 0 := by decide
private lemma zmod3_2_eq : (2 : ZMod 3) = 2 * 1 := by decide
private lemma zmod3_qf532 : qfPoly (5 : ZMod 3) 3 2 = 0 := by unfold qfPoly; decide
private lemma zmod3_1_add_0_add_1_ne : (1 : ZMod 3) * 1 + 1 * 0 + 1 * 1 ≠ 0 := by decide

/-- Exact `diskParamPt Q 0 = mapPt (Rat.castHom ℚ_[7]) (P_i_pt ℚ)` for all 7 occupied disks. -/
lemma diskParamPt_rat_zero_occ (Q : Disk11) :
    match Q with
    | .P0 => diskParamPt .P0 0 = mapPt (Rat.castHom ℚ_[7]) (P0_pt ℚ)
    | .P1 => diskParamPt .P1 0 = mapPt (Rat.castHom ℚ_[7]) (P1_pt ℚ)
    | .P2 => diskParamPt .P2 0 = mapPt (Rat.castHom ℚ_[7]) (P2_pt ℚ)
    | .P3 => diskParamPt .P3 0 = mapPt (Rat.castHom ℚ_[7]) (P3_pt ℚ)
    | .P4 => diskParamPt .P4 0 = mapPt (Rat.castHom ℚ_[7]) (P4_pt ℚ)
    | .P5 => diskParamPt .P5 0 = mapPt (Rat.castHom ℚ_[7]) (P5_pt ℚ)
    | .P6 => diskParamPt .P6 0 = mapPt (Rat.castHom ℚ_[7]) (P6_pt ℚ)
    | _ => True := by
  have hev0 : ∀ ps : PowerSeries ℤ_[7], evalPS (7 * 0) (dvd_mul_right 7 0) ps = PowerSeries.coeff 0 ps := fun ps => by
    change evalPSFun (7 * 0) ps = _; rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
  cases Q with
  | P0 =>
    rw [diskParamPt_P0_zero]; exact (mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩)
  | P1 => rw [diskParamPt_P1_zero, mapPt_P1]
  | P2 => rw [diskParamPt_P2_zero, mapPt_P2]
  | P3 => rw [diskParamPt_P3_zero, mapPt_P3]
  | P4 => rw [diskParamPt_P4_zero, mapPt_P4]
  | P5 =>
    rw [mapPt_P5]; unfold diskParamPt; rw [P5_pt, mkPt_eq_iff]
    refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩ <;>
    · simp only [one_mul, diskParam, DiskSpec.param, hev0]
      first | rw [(diskSpec .P5).coeff0_coords.1] | rw [(diskSpec .P5).coeff0_coords.2.1] | rw [(diskSpec .P5).coeff0_coords.2.2]
      simp [diskSpec]
  | P6 => rw [diskParamPt_P6_zero, mapPt_P6]
  | V0 | V1 | V2 | V3 => trivial

/-- Map of a rational `divDiffPt P Q` into `Div0 ℚ_[7]`. -/
lemma mapDiv0Q7_divDiffPt_eq (P Q : QfPoint ℚ) (dP dQ : Disk11)
    (hP : diskParamPt dP 0 = mapPt (Rat.castHom ℚ_[7]) P)
    (hQ : diskParamPt dQ 0 = mapPt (Rat.castHom ℚ_[7]) Q) :
    mapDiv0Q7 (divDiffPt P Q) = baseDiv0Q7 dP - baseDiv0Q7 dQ := by
  apply Subtype.ext
  change mapDiv (Rat.castHom ℚ_[7]) (Finsupp.single (ptPlace P) 1 - Finsupp.single (ptPlace Q) 1) =
    (Finsupp.single (ptPlace (diskParamPt dP 0)) 1 - Finsupp.single (Place.inf .P0) 1) -
    (Finsupp.single (ptPlace (diskParamPt dQ 0)) 1 - Finsupp.single (Place.inf .P0) 1)
  rw [map_sub, mapDiv_ptPlace, mapDiv_ptPlace, ← hP, ← hQ]; abel

/-- Zero-away pairing identity for 4 coprime rational points. -/
lemma hGlob_ratPt_pair_eq_neg_h7Loc_occ
    {P1 P2 P3 P4 : QfPoint ℚ}
    (x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : ℤ)
    (h1 : ∃ hne hQ, P1 = mkPt (x1 : ℚ) (y1 : ℚ) (z1 : ℚ) hne hQ)
    (h2 : ∃ hne hQ, P2 = mkPt (x2 : ℚ) (y2 : ℚ) (z2 : ℚ) hne hQ)
    (h3 : ∃ hne hQ, P3 = mkPt (x3 : ℚ) (y3 : ℚ) (z3 : ℚ) hne hQ)
    (h4 : ∃ hne hQ, P4 = mkPt (x4 : ℚ) (y4 : ℚ) (z4 : ℚ) hne hQ)
    (g13 : Int.gcd (x1 * y3 - y1 * x3) (Int.gcd (x1 * z3 - z1 * x3) (y1 * z3 - z1 * y3)) = 1)
    (g14 : Int.gcd (x1 * y4 - y1 * x4) (Int.gcd (x1 * z4 - z1 * x4) (y1 * z4 - z1 * y4)) = 1)
    (g23 : Int.gcd (x2 * y3 - y2 * x3) (Int.gcd (x2 * z3 - z2 * x3) (y2 * z3 - z2 * y3)) = 1)
    (g24 : Int.gcd (x2 * y4 - y2 * x4) (Int.gcd (x2 * z4 - z2 * x4) (y2 * z4 - z2 * y4)) = 1) :
    hGlob (jEmb P1 - jEmb P2) (jEmb P3 - jEmb P4) = -h7Loc (divDiffPt P1 P2) (divDiffPt P3 P4) := by
  classical
  have hne : ∀ (P Q : QfPoint ℚ) (ax ay az bx by_ bz : ℤ),
      (∃ hne hQ, P = mkPt (ax : ℚ) (ay : ℚ) (az : ℚ) hne hQ) →
      (∃ hne hQ, Q = mkPt (bx : ℚ) (by_ : ℚ) (bz : ℚ) hne hQ) →
      Int.gcd (ax * by_ - ay * bx) (Int.gcd (ax * bz - az * bx) (ay * bz - az * by_)) = 1 →
      P ≠ Q := fun P Q ax ay az bx by_ bz ⟨_, _, hP⟩ ⟨_, _, hQ⟩ hg hPQ => by
    rw [hP, hQ] at hPQ
    rcases mkPt_eq_iff.mp hPQ with ⟨c, _, hx, hy, hz⟩
    have hm1 : ax * by_ - ay * bx = 0 := Int.cast_injective (α := ℚ) (by push_cast; rw [hx, hy]; ring)
    have hm2 : ax * bz - az * bx = 0 := Int.cast_injective (α := ℚ) (by push_cast; rw [hx, hz]; ring)
    have hm3 : ay * bz - az * by_ = 0 := Int.cast_injective (α := ℚ) (by push_cast; rw [hy, hz]; ring)
    rw [hm1, hm2, hm3] at hg; norm_num at hg
  have hdisj : Disjoint (divDiffPt P1 P2).1.support (divDiffPt P3 P4).1.support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with ha | hb <;>
      rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with hc | hd
    · exact hne _ _ _ _ _ _ _ _ h1 h3 g13 (ptPlace_injective ℚ
        ((Finset.mem_singleton.mp (Finsupp.support_single_subset ha)).symm.trans
         (Finset.mem_singleton.mp (Finsupp.support_single_subset hc))))
    · exact hne _ _ _ _ _ _ _ _ h1 h4 g14 (ptPlace_injective ℚ
        ((Finset.mem_singleton.mp (Finsupp.support_single_subset ha)).symm.trans
         (Finset.mem_singleton.mp (Finsupp.support_single_subset hd))))
    · exact hne _ _ _ _ _ _ _ _ h2 h3 g23 (ptPlace_injective ℚ
        ((Finset.mem_singleton.mp (Finsupp.support_single_subset hb)).symm.trans
         (Finset.mem_singleton.mp (Finsupp.support_single_subset hc))))
    · exact hne _ _ _ _ _ _ _ _ h2 h4 g24 (ptPlace_injective ℚ
        ((Finset.mem_singleton.mp (Finsupp.support_single_subset hb)).symm.trans
         (Finset.mem_singleton.mp (Finsupp.support_single_subset hd))))
  rw [← mkPic0_divDiffPt, ← mkPic0_divDiffPt,
    hGlob_eq_decomp (smoothAt13_divDiffPt P1 P2) hdisj,
    hAwaySum_four_rat_pts_zero_of_coprime x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 h1 h2 h3 h4 g13 g14 g23 g24, add_zero]

private lemma baseDiv0Q7_P0_eq_zero : baseDiv0Q7 .P0 = 0 := Subtype.ext (by
  change Finsupp.single (ptPlace (diskParamPt (infPlaceToDisk .P0) 0)) 1 - Finsupp.single (Place.inf .P0) 1 = 0
  rw [ptPlace_diskParamPt_inf .P0, sub_self])

/-- Exact `h7LocQ7` specialization of `hGlob_ratPt_pair_eq_neg_h7Loc_occ` on `(Q - P0, A - B)`. -/
lemma hGlob_base_pair_eq_neg_h7LocQ7 {Q_pt A_pt B_pt : QfPoint ℚ} (Q A B : Disk11)
    (hQ : diskParamPt Q 0 = mapPt (Rat.castHom ℚ_[7]) Q_pt)
    (hA : diskParamPt A 0 = mapPt (Rat.castHom ℚ_[7]) A_pt)
    (hB : diskParamPt B 0 = mapPt (Rat.castHom ℚ_[7]) B_pt)
    (xq yq zq xa ya za xb yb zb : ℤ)
    (hcQ : ∃ hne hq, Q_pt = mkPt (xq : ℚ) (yq : ℚ) (zq : ℚ) hne hq)
    (hcA : ∃ hne hq, A_pt = mkPt (xa : ℚ) (ya : ℚ) (za : ℚ) hne hq)
    (hcB : ∃ hne hq, B_pt = mkPt (xb : ℚ) (yb : ℚ) (zb : ℚ) hne hq)
    (gQA : Int.gcd (xq * ya - yq * xa) (Int.gcd (xq * za - zq * xa) (yq * za - zq * ya)) = 1)
    (gQB : Int.gcd (xq * yb - yq * xb) (Int.gcd (xq * zb - zq * xb) (yq * zb - zq * yb)) = 1)
    (g0A : Int.gcd (1 * ya - 0 * xa) (Int.gcd (1 * za - 0 * xa) (0 * za - 0 * ya)) = 1)
    (g0B : Int.gcd (1 * yb - 0 * xb) (Int.gcd (1 * zb - 0 * xb) (0 * zb - 0 * yb)) = 1) :
    hGlob (jEmb Q_pt) (jEmb A_pt - jEmb B_pt) =
      -h7LocQ7 (baseDiv0Q7 Q) (baseDiv0Q7 A - baseDiv0Q7 B) := by
  have h0 : diskParamPt .P0 0 = mapPt (Rat.castHom ℚ_[7]) (P0_pt ℚ) := diskParamPt_rat_zero_occ .P0
  have h := hGlob_ratPt_pair_eq_neg_h7Loc_occ xq yq zq 1 0 0 xa ya za xb yb zb
    hcQ pt_coords_P0_occ hcA hcB gQA gQB g0A g0B
  rw [jEmb_P0_occ, sub_zero] at h
  rw [h]; congr 1
  change h7LocQ7 (mapDiv0Q7 (divDiffPt Q_pt (P0_pt ℚ))) (mapDiv0Q7 (divDiffPt A_pt B_pt)) = _
  rw [mapDiv0Q7_divDiffPt_eq Q_pt (P0_pt ℚ) Q .P0 hQ h0, baseDiv0Q7_P0_eq_zero, sub_zero,
      mapDiv0Q7_divDiffPt_eq A_pt B_pt A B hA hB]

private lemma ratPt_red_ne_of_not_dvd_minor {P Q : QfPoint ℚ} (ax ay az bx by_ bz : ℤ)
    (hP : ∃ hne hQ, P = mkPt (ax : ℚ) (ay : ℚ) (az : ℚ) hne hQ)
    (hQ : ∃ hne hQ, Q = mkPt (bx : ℚ) (by_ : ℚ) (bz : ℚ) hne hQ)
    (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (hnd : ¬ ((q : ℤ) ∣ ax * by_ - ay * bx ∧ (q : ℤ) ∣ ax * bz - az * bx ∧ (q : ℤ) ∣ ay * bz - az * by_)) :
    redPt_ZMod q P ≠ redPt_ZMod q Q := by
  rcases hP with ⟨hneA, hQA, rfl⟩; rcases hQ with ⟨hneB, hQB, rfl⟩
  have hQA_int : qfPoly ax ay az = 0 := Int.cast_injective (α := ℚ) (by simpa [qfPoly] using hQA)
  have hQB_int : qfPoly bx by_ bz = 0 := Int.cast_injective (α := ℚ) (by simpa [qfPoly] using hQB)
  have hA_ne : (ax : ZMod q) ≠ 0 ∨ (ay : ZMod q) ≠ 0 ∨ (az : ZMod q) ≠ 0 := by
    by_contra h0; push Not at h0
    have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd ax q).mp h0.1
    have hy := (ZMod.intCast_zmod_eq_zero_iff_dvd ay q).mp h0.2.1
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd az q).mp h0.2.2
    exact hnd ⟨dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _),
      dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hz _),
      dvd_sub (dvd_mul_of_dvd_left hy _) (dvd_mul_of_dvd_left hz _)⟩
  have hB_ne : (bx : ZMod q) ≠ 0 ∨ (by_ : ZMod q) ≠ 0 ∨ (bz : ZMod q) ≠ 0 := by
    by_contra h0; push Not at h0
    have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd bx q).mp h0.1
    have hy := (ZMod.intCast_zmod_eq_zero_iff_dvd by_ q).mp h0.2.1
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd bz q).mp h0.2.2
    exact hnd ⟨dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _),
      dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hx _),
      dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hy _)⟩
  have hredA : redPt_ZMod q (mkPt (ax : ℚ) (ay : ℚ) (az : ℚ) hneA hQA) =
      mkPt (ax : ZMod q) (ay : ZMod q) (az : ZMod q) hA_ne
        (by simpa [qfPoly] using congrArg (Int.castRingHom (ZMod q)) hQA_int) := by
    unfold redPt_ZMod; simpa [eq_intCast] using specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod q)) hQA_int hA_ne
  have hredB : redPt_ZMod q (mkPt (bx : ℚ) (by_ : ℚ) (bz : ℚ) hneB hQB) =
      mkPt (bx : ZMod q) (by_ : ZMod q) (bz : ZMod q) hB_ne
        (by simpa [qfPoly] using congrArg (Int.castRingHom (ZMod q)) hQB_int) := by
    unfold redPt_ZMod; simpa [eq_intCast] using specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod q)) hQB_int hB_ne
  rw [hredA, hredB]; intro heq
  rcases mkPt_eq_iff.mp heq with ⟨c, _, hx, hy, hz⟩
  refine hnd ⟨?_, ?_, ?_⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by push_cast; rw [hx, hy]; ring)
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by push_cast; rw [hx, hz]; ring)
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by push_cast; rw [hy, hz]; ring)

private lemma ratPt_red13_ne_of_not_dvd_minor {P Q : QfPoint ℚ} (ax ay az bx by_ bz : ℤ)
    (hP : ∃ hne hQ, P = mkPt (ax : ℚ) (ay : ℚ) (az : ℚ) hne hQ)
    (hQ : ∃ hne hQ, Q = mkPt (bx : ℚ) (by_ : ℚ) (bz : ℚ) hne hQ)
    (hnd : ¬ ((13 : ℤ) ∣ ax * by_ - ay * bx ∧ (13 : ℤ) ∣ ax * bz - az * bx ∧ (13 : ℤ) ∣ ay * bz - az * by_)) :
    redPt13 (mapPt (Rat.castHom Qbar) P) ≠ redPt13 (mapPt (Rat.castHom Qbar) Q) := by
  rcases hP with ⟨hneA, hQA, rfl⟩; rcases hQ with ⟨hneB, hQB, rfl⟩
  have hQA_int : qfPoly ax ay az = 0 := Int.cast_injective (α := ℚ) (by simpa [qfPoly] using hQA)
  have hQB_int : qfPoly bx by_ bz = 0 := Int.cast_injective (α := ℚ) (by simpa [qfPoly] using hQB)
  have hdiv13 : ∀ n : ℤ, ψ13 (n : O13) = 0 → (13 : ℤ) ∣ n := fun n hn => by
    have hzm : (n : ZMod 13) = 0 := by
      apply (ZMod.castHom (dvd_refl 13) k13).injective
      simpa [map_intCast, map_zero] using hn
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 13).mp hzm
  have hA_ne : ψ13 (ax : O13) ≠ 0 ∨ ψ13 (ay : O13) ≠ 0 ∨ ψ13 (az : O13) ≠ 0 := by
    by_contra h0; push Not at h0
    have hx := hdiv13 _ h0.1; have hy := hdiv13 _ h0.2.1; have hz := hdiv13 _ h0.2.2
    exact hnd ⟨dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _),
      dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hz _),
      dvd_sub (dvd_mul_of_dvd_left hy _) (dvd_mul_of_dvd_left hz _)⟩
  have hB_ne : ψ13 (bx : O13) ≠ 0 ∨ ψ13 (by_ : O13) ≠ 0 ∨ ψ13 (bz : O13) ≠ 0 := by
    by_contra h0; push Not at h0
    have hx := hdiv13 _ h0.1; have hy := hdiv13 _ h0.2.1; have hz := hdiv13 _ h0.2.2
    exact hnd ⟨dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _),
      dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hx _),
      dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hy _)⟩
  have hQA_O : qfPoly (ax : O13) (ay : O13) (az : O13) = 0 := by
    simpa [qfPoly] using congrArg (Int.castRingHom O13) hQA_int
  have hQB_O : qfPoly (bx : O13) (by_ : O13) (bz : O13) = 0 := by
    simpa [qfPoly] using congrArg (Int.castRingHom O13) hQB_int
  have hcoe : ∀ n : ℤ, ((n : O13) : Qbar) = (n : Qbar) := fun n => map_intCast O13.subtype n
  have hneA_bar : ((ax : O13) : Qbar) ≠ 0 ∨ ((ay : O13) : Qbar) ≠ 0 ∨ ((az : O13) : Qbar) ≠ 0 := by
    rcases hneA with h | h | h
    · exact Or.inl (by rw [hcoe]; exact_mod_cast h)
    · exact Or.inr (Or.inl (by rw [hcoe]; exact_mod_cast h))
    · exact Or.inr (Or.inr (by rw [hcoe]; exact_mod_cast h))
  have hneB_bar : ((bx : O13) : Qbar) ≠ 0 ∨ ((by_ : O13) : Qbar) ≠ 0 ∨ ((bz : O13) : Qbar) ≠ 0 := by
    rcases hneB with h | h | h
    · exact Or.inl (by rw [hcoe]; exact_mod_cast h)
    · exact Or.inr (Or.inl (by rw [hcoe]; exact_mod_cast h))
    · exact Or.inr (Or.inr (by rw [hcoe]; exact_mod_cast h))
  have hQA_bar : qfPoly ((ax : O13) : Qbar) ((ay : O13) : Qbar) ((az : O13) : Qbar) = 0 := by
    simp only [hcoe]; simpa [qfPoly] using congrArg (Int.castRingHom Qbar) hQA_int
  have hQB_bar : qfPoly ((bx : O13) : Qbar) ((by_ : O13) : Qbar) ((bz : O13) : Qbar) = 0 := by
    simp only [hcoe]; simpa [qfPoly] using congrArg (Int.castRingHom Qbar) hQB_int
  have hmapA : mapPt (Rat.castHom Qbar) (mkPt (ax : ℚ) (ay : ℚ) (az : ℚ) hneA hQA) =
      mkPt ((ax : O13) : Qbar) ((ay : O13) : Qbar) ((az : O13) : Qbar) hneA_bar hQA_bar := by
    apply mkPt_eq_iff.mpr; refine ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  have hmapB : mapPt (Rat.castHom Qbar) (mkPt (bx : ℚ) (by_ : ℚ) (bz : ℚ) hneB hQB) =
      mkPt ((bx : O13) : Qbar) ((by_ : O13) : Qbar) ((bz : O13) : Qbar) hneB_bar hQB_bar := by
    apply mkPt_eq_iff.mpr; refine ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  rw [hmapA, hmapB, redPt13_mkPt_primitive hQA_O hA_ne, redPt13_mkPt_primitive hQB_O hB_ne]
  intro heq; rcases mkPt_eq_iff.mp heq with ⟨c, _, hx, hy, hz⟩
  refine hnd ⟨?_, ?_, ?_⟩
  · exact hdiv13 _ (by simp only [Int.cast_sub, Int.cast_mul, map_sub, map_mul, hx, hy]; ring)
  · exact hdiv13 _ (by simp only [Int.cast_sub, Int.cast_mul, map_sub, map_mul, hx, hz]; ring)
  · exact hdiv13 _ (by simp only [Int.cast_sub, Int.cast_mul, map_sub, map_mul, hy, hz]; ring)

private lemma interGood_3_P6_P3_sub_P4 :
    interGood 3 (divDiffPt (P6_pt ℚ) (P0_pt ℚ)) (divDiffPt (P3_pt ℚ) (P4_pt ℚ)) = 1 := by
  classical
  let D := divDiffPt (P6_pt ℚ) (P0_pt ℚ)
  let E := divDiffPt (P3_pt ℚ) (P4_pt ℚ)
  have hDE : Disjoint D.1.support E.1.support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with a | b <;>
      rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with c | d
    · have h := ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset a)).symm.trans (Finset.mem_singleton.mp (Finsupp.support_single_subset c)))
      rcases mkPt_eq_iff.mp h with ⟨t, _, h1, h2, _⟩; linarith
    · have h := ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset a)).symm.trans (Finset.mem_singleton.mp (Finsupp.support_single_subset d)))
      rcases mkPt_eq_iff.mp h with ⟨t, _, h1, h2, _⟩; linarith
    · have h := ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset b)).symm.trans (Finset.mem_singleton.mp (Finsupp.support_single_subset c)))
      rcases mkPt_eq_iff.mp h with ⟨t, _, h1, _, h3⟩; linarith
    · have h := ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset b)).symm.trans (Finset.mem_singleton.mp (Finsupp.support_single_subset d)))
      rcases mkPt_eq_iff.mp h with ⟨t, _, h1, _, h3⟩; linarith
  rw [interGood_symm 3 D E]
  have hL1_ne : L1_V1_b ℚ ≠ 0 := fun h0 => by
    have h := evalV_linFormV1 (1 : ℚ) 1 1 1 0 0 (by unfold qfPoly; ring)
    change evalV 1 (L1_V1_b ℚ) 1 0 0 = _ at h; rw [h0, evalV_zero] at h; norm_num at h
  let f : (QfFuncField ℚ)ˣ := toFuncFieldUnit 1 (L1_V1_b ℚ) hL1_ne / toFuncFieldUnit 1 certLineXmZ_V1 certLineXmZ_ne_zero_occ
  have hf_div : divFuncRaw f = divHom 1 (L1_V1_b ℚ) hL1_ne - divHom 1 certLineXmZ_V1 certLineXmZ_ne_zero_occ := by
    ext v; simp only [f, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
  have hL1Z : L1_V1_b ℚ = mapV 1 (algebraMap ℤ ℚ) (linFormV1 (1 : ℤ) 1 1) := by
    simp [L1_V1_b, mapV_linFormV1]
  have hL1bar : mapV 1 (Int.castRingHom (ZMod 3)) (linFormV1 (1 : ℤ) 1 1) ≠ 0 := fun h0 => by
    have h := evalV_linFormV1 ((Int.castRingHom (ZMod 3)) 1) ((Int.castRingHom (ZMod 3)) 1) ((Int.castRingHom (ZMod 3)) 1) 1 0 0 (by unfold qfPoly; ring)
    rw [← mapV_linFormV1 (Int.castRingHom (ZMod 3)) (1 : ℤ) 1 1, h0, evalV_zero] at h
    norm_num at h
  have hred_P0 : redPt_ZMod 3 (P0_pt ℚ) = P0_pt (ZMod 3) := by
    simpa [redPt_ZMod, P0_pt] using specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 3))
      (by unfold qfPoly; norm_num : qfPoly (1 : ℤ) 0 0 = 0) (Or.inl (by norm_num))
  have hred_P1 : redPt_ZMod 3 (P1_pt ℚ) = P1_pt (ZMod 3) := by
    simpa [redPt_ZMod, P1_pt] using specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 3))
      (by unfold qfPoly; norm_num : qfPoly (0 : ℤ) 1 0 = 0) (Or.inr (Or.inl (by norm_num)))
  have hred_P4 : redPt_ZMod 3 (P4_pt ℚ) = P4_pt (ZMod 3) := by
    simpa [redPt_ZMod, P4_pt] using specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 3))
      (by unfold qfPoly; norm_num : qfPoly (1 : ℤ) 1 1 = 0) (Or.inl (by norm_num))
  have hred_P5 : redPt_ZMod 3 (P5_pt ℚ) = P5_pt (ZMod 3) := by
    simpa [redPt_ZMod, P5_pt] using specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 3))
      (by unfold qfPoly; norm_num : qfPoly (1 : ℤ) (-1) 1 = 0) (Or.inl (by norm_num))
  have hred_P6 : redPt_ZMod 3 (P6_pt ℚ) = P3_pt (ZMod 3) := by
    have h1 : redPt_ZMod 3 (P6_pt ℚ) = mkPt (5 : ZMod 3) 3 2 (Or.inl zmod3_5_ne) zmod3_qf532 := by
      simpa [redPt_ZMod, P6_pt] using specPt_mkPt_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 3))
        (by unfold qfPoly; norm_num : qfPoly (5 : ℤ) 3 2 = 0) (Or.inl (by simpa using zmod3_5_ne))
    rw [h1, P3_pt, mkPt_eq_iff]; exact ⟨2, zmod3_2_ne, zmod3_5_eq, zmod3_3_eq, zmod3_2_eq⟩
  have hmv : E.1 + divFuncRaw f = divHom 1 (L1_V1_b ℚ) hL1_ne -
      (Finsupp.single (ptPlace (P1_pt ℚ)) 1 + (2 : ℤ) • Finsupp.single (ptPlace (P4_pt ℚ)) 1 +
       Finsupp.single (ptPlace (P5_pt ℚ)) 1) := by
    rw [hf_div, divHom_certLineXmZ]; dsimp only [E, divDiffPt]
    ext v; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  have hred_sub_le : ∀ (A B : Stage2.Div ℚ) (u : Place (ZMod 3)),
      redAbs 3 (A - B) u ≤ redAbs 3 A u + redAbs 3 B u := fun A B u => by
    rw [sub_eq_add_neg]; exact (redAbs_add_le 3 A (-B) u).trans (by rw [redAbs_neg, Finsupp.add_apply])
  have hred_disj : Disjoint (redAbs 3 (E.1 + divFuncRaw f)).support (redAbs 3 D.1).support := by
    rw [Finset.disjoint_right]; intro v hvD hvE
    have hDsub : (redAbs 3 D.1).support ⊆ {ptPlace (P3_pt (ZMod 3)), ptPlace (P0_pt (ZMod 3))} := fun u hu => by
      have hle := hred_sub_le (Finsupp.single (ptPlace (P6_pt ℚ)) 1) (Finsupp.single (ptPlace (P0_pt ℚ)) 1) u
      have hpos : (0 : ℤ) < redAbs 3 (Finsupp.single (ptPlace (P6_pt ℚ)) 1 - Finsupp.single (ptPlace (P0_pt ℚ)) 1) u :=
        lt_of_le_of_ne (redAbs_nonneg 3 _ u) (Ne.symm (Finsupp.mem_support_iff.mp hu))
      have h1 : redAbs 3 (Finsupp.single (ptPlace (P6_pt ℚ)) 1) = Finsupp.single (ptPlace (P3_pt (ZMod 3))) 1 := by
        rw [redAbs_of_nonneg 3 (Finsupp.single_nonneg.mpr (by norm_num)), redDiv_ZMod, specDiv_ptPlace]
        exact congrArg (fun p => Finsupp.single (ptPlace p) 1) hred_P6
      have h2 : redAbs 3 (Finsupp.single (ptPlace (P0_pt ℚ)) 1) = Finsupp.single (ptPlace (P0_pt (ZMod 3))) 1 := by
        rw [redAbs_of_nonneg 3 (Finsupp.single_nonneg.mpr (by norm_num)), redDiv_ZMod, specDiv_ptPlace]
        exact congrArg (fun p => Finsupp.single (ptPlace p) 1) hred_P0
      rw [h1, h2] at hle
      by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hle; omega
    have hv_cases := hDsub hvD
    have hposE : (0 : ℤ) < redAbs 3 (E.1 + divFuncRaw f) v :=
      lt_of_le_of_ne (redAbs_nonneg 3 _ v) (Ne.symm (Finsupp.mem_support_iff.mp hvE))
    rw [hmv] at hposE
    have hleE := hred_sub_le (divHom 1 (L1_V1_b ℚ) hL1_ne)
      (Finsupp.single (ptPlace (P1_pt ℚ)) 1 + (2 : ℤ) • Finsupp.single (ptPlace (P4_pt ℚ)) 1 +
       Finsupp.single (ptPlace (P5_pt ℚ)) 1) v
    have hL1red : redAbs 3 (divHom 1 (L1_V1_b ℚ) hL1_ne) =
        divHom 1 (mapV 1 (Int.castRingHom (ZMod 3)) (linFormV1 (1 : ℤ) 1 1)) hL1bar := by
      rw [redAbs_of_nonneg 3 (divHom_nonneg 1 _ _), redDiv_ZMod]
      have heq : divHom 1 (L1_V1_b ℚ) hL1_ne = divHom 1 (mapV 1 (algebraMap ℤ ℚ) (linFormV1 (1 : ℤ) 1 1)) (hL1Z ▸ hL1_ne) := by congr 1
      rw [heq]; exact specDiv_divHom_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 3)) (linFormV1 1 1 1) hL1bar
    have hneg_nn : (0 : Stage2.Div ℚ) ≤ Finsupp.single (ptPlace (P1_pt ℚ)) 1 + (2 : ℤ) • Finsupp.single (ptPlace (P4_pt ℚ)) 1 +
        Finsupp.single (ptPlace (P5_pt ℚ)) 1 := add_nonneg (add_nonneg (Finsupp.single_nonneg.mpr (by norm_num)) (smul_nonneg (by norm_num) (Finsupp.single_nonneg.mpr (by norm_num))))
        (Finsupp.single_nonneg.mpr (by norm_num))
    have hneg_red : redAbs 3 (Finsupp.single (ptPlace (P1_pt ℚ)) 1 + (2 : ℤ) • Finsupp.single (ptPlace (P4_pt ℚ)) 1 +
        Finsupp.single (ptPlace (P5_pt ℚ)) 1) =
        Finsupp.single (ptPlace (P1_pt (ZMod 3))) 1 + (2 : ℤ) • Finsupp.single (ptPlace (P4_pt (ZMod 3))) 1 +
        Finsupp.single (ptPlace (P5_pt (ZMod 3))) 1 := by
      rw [redAbs_of_nonneg 3 hneg_nn, redDiv_ZMod, map_add, map_add, map_zsmul, specDiv_ptPlace, specDiv_ptPlace, specDiv_ptPlace]
      change Finsupp.single (ptPlace (redPt_ZMod 3 (P1_pt ℚ))) 1 + (2 : ℤ) • Finsupp.single (ptPlace (redPt_ZMod 3 (P4_pt ℚ))) 1 +
        Finsupp.single (ptPlace (redPt_ZMod 3 (P5_pt ℚ))) 1 = _
      rw [hred_P1, hred_P4, hred_P5]
    rw [hL1red, hneg_red, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hleE
    have hL1_zero : divHom 1 (mapV 1 (Int.castRingHom (ZMod 3)) (linFormV1 (1 : ℤ) 1 1)) hL1bar v = 0 := by
      refine le_antisymm (not_lt.mp fun hp => ?_) (divHom_nonneg 1 _ _ v)
      rcases Finset.mem_insert.mp hv_cases with rfl | hv0
      · rw [P3_pt, divHom_ptPlace_pos_iff, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)] at hp
        exact zmod3_1_add_0_add_1_ne (by simpa using hp)
      · rw [Finset.mem_singleton.mp hv0, P0_pt, divHom_ptPlace_pos_iff, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)] at hp
        simp at hp
    have hne_pt : ∀ (P Q : QfPoint (ZMod 3)), P ≠ Q → Finsupp.single (ptPlace P) (1 : ℤ) (ptPlace Q) = 0 :=
      fun P Q h => Finsupp.single_eq_of_ne (fun e => h (ptPlace_injective (ZMod 3) e.symm))
    have h13 : P1_pt (ZMod 3) ≠ P3_pt (ZMod 3) := fun h => by rcases mkPt_eq_iff.mp h with ⟨c, _, _, hy, _⟩; simp at hy
    have h43 : P4_pt (ZMod 3) ≠ P3_pt (ZMod 3) := fun h => by rcases mkPt_eq_iff.mp h with ⟨c, _, _, hy, _⟩; simp at hy
    have h53 : P5_pt (ZMod 3) ≠ P3_pt (ZMod 3) := fun h => by rcases mkPt_eq_iff.mp h with ⟨c, _, _, hy, _⟩; simp at hy
    have h10 : P1_pt (ZMod 3) ≠ P0_pt (ZMod 3) := fun h => by rcases mkPt_eq_iff.mp h with ⟨c, _, _, hy, _⟩; simp at hy
    have h40 : P4_pt (ZMod 3) ≠ P0_pt (ZMod 3) := fun h => by rcases mkPt_eq_iff.mp h with ⟨c, _, _, hy, _⟩; simp at hy
    have h50 : P5_pt (ZMod 3) ≠ P0_pt (ZMod 3) := fun h => by rcases mkPt_eq_iff.mp h with ⟨c, _, _, hy, _⟩; simp at hy
    rw [hL1_zero, zero_add] at hleE
    rcases Finset.mem_insert.mp hv_cases with rfl | hv0
    · rw [hne_pt _ _ h13, hne_pt _ _ h43, hne_pt _ _ h53] at hleE; omega
    · obtain rfl := Finset.mem_singleton.mp hv0
      rw [hne_pt _ _ h10, hne_pt _ _ h40, hne_pt _ _ h50] at hleE; omega
  rw [interGood_eq_neg_padicValRat 3 hDE.symm f hred_disj]
  have hev6 : evalV 1 (L1_V1_b ℚ) 5 3 2 = 10 ∧ evalV 1 certLineXmZ_V1 5 3 2 = 3 := by
    refine ⟨?_, ?_⟩
    · unfold L1_V1_b; rw [evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num
    · unfold certLineXmZ_V1; rw [evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num
  have hev0 : evalV 1 (L1_V1_b ℚ) 1 0 0 = 1 ∧ evalV 1 certLineXmZ_V1 1 0 0 = 1 := by
    refine ⟨?_, ?_⟩
    · unfold L1_V1_b; rw [evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num
    · unfold certLineXmZ_V1; rw [evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num
  have hord6 : ordAt (ptPlace (P6_pt ℚ)) f = 0 := by
    have hpl := congrFun (congrArg DFunLike.coe hf_div) (ptPlace (P6_pt ℚ))
    change ordAt _ f = _ at hpl; rw [hpl, Finsupp.sub_apply]
    have h1 : divHom 1 (L1_V1_b ℚ) hL1_ne (ptPlace (P6_pt ℚ)) = 0 :=
      le_antisymm (not_lt.mp ((divHom_ptPlace_pos_iff 1 _ hL1_ne 5 3 2 (Or.inl (by norm_num)) (by unfold qfPoly; ring)).not.mpr (by rw [hev6.1]; norm_num))) (divHom_nonneg 1 _ _ _)
    have h2 : divHom 1 certLineXmZ_V1 certLineXmZ_ne_zero_occ (ptPlace (P6_pt ℚ)) = 0 :=
      le_antisymm (not_lt.mp ((divHom_ptPlace_pos_iff 1 _ certLineXmZ_ne_zero_occ 5 3 2 (Or.inl (by norm_num)) (by unfold qfPoly; ring)).not.mpr (by rw [hev6.2]; norm_num))) (divHom_nonneg 1 _ _ _)
    rw [h1, h2, sub_self]
  have hord0 : ordAt (ptPlace (P0_pt ℚ)) f = 0 := by
    have hpl := congrFun (congrArg DFunLike.coe hf_div) (ptPlace (P0_pt ℚ))
    change ordAt _ f = _ at hpl; rw [hpl, Finsupp.sub_apply]
    have h1 : divHom 1 (L1_V1_b ℚ) hL1_ne (ptPlace (P0_pt ℚ)) = 0 :=
      le_antisymm (not_lt.mp ((divHom_ptPlace_pos_iff 1 _ hL1_ne 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring)).not.mpr (by rw [hev0.1]; norm_num))) (divHom_nonneg 1 _ _ _)
    have h2 : divHom 1 certLineXmZ_V1 certLineXmZ_ne_zero_occ (ptPlace (P0_pt ℚ)) = 0 :=
      le_antisymm (not_lt.mp ((divHom_ptPlace_pos_iff 1 _ certLineXmZ_ne_zero_occ 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring)).not.mpr (by rw [hev0.2]; norm_num))) (divHom_nonneg 1 _ _ _)
    rw [h1, h2, sub_self]
  have hnr6 : normRes (ptPlace (P6_pt ℚ)) f.val = (10 : ℚ) / 3 := by
    change normRes (ptPlace (P6_pt ℚ)) (toFuncField 1 (L1_V1_b ℚ) / toFuncField 1 certLineXmZ_V1) = _
    rw [P6_pt, normRes_ptPlace_divHomRatio _ _ (Or.inl (by norm_num)) (by unfold qfPoly; ring) (by rw [hev6.2]; norm_num), hev6.1, hev6.2]
  have hnr0 : normRes (ptPlace (P0_pt ℚ)) f.val = 1 := by
    change normRes (ptPlace (P0_pt ℚ)) (toFuncField 1 (L1_V1_b ℚ) / toFuncField 1 certLineXmZ_V1) = _
    rw [P0_pt, normRes_ptPlace_divHomRatio _ _ (Or.inl one_ne_zero) (by unfold qfPoly; ring) (by rw [hev0.2]; norm_num), hev0.1, hev0.2, div_one]
  have heval : evalDiv f D.1 = (10 : ℚ) / 3 := by
    have h1 : ∀ v ∈ (Finsupp.single (ptPlace (P6_pt ℚ)) (1 : ℤ)).support, ordAt v f = 0 :=
      fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact hord6
    have h2 : ∀ v ∈ (Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ)).support, ordAt v f = 0 :=
      fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact hord0
    have h2n : ∀ v ∈ (-(Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ))).support, ordAt v f = 0 :=
      fun v hv => h2 v (by rwa [Finsupp.support_neg] at hv)
    change evalDiv f (Finsupp.single (ptPlace (P6_pt ℚ)) 1 - Finsupp.single (ptPlace (P0_pt ℚ)) 1) = _
    rw [sub_eq_add_neg, evalDiv_add f h1 h2n,
      show -(Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ)) = (-1 : ℤ) • Finsupp.single (ptPlace (P0_pt ℚ)) 1 by simp,
      evalDiv_zsmul f (-1) h2, evalDiv_single, evalDiv_single, hnr6, hnr0]; norm_num
  have hm10 : multiplicity (3 : ℕ) 10 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  have hm3 : multiplicity (3 : ℕ) 3 = 1 := Nat.multiplicity_self (by decide)
  rw [heval, padicValRat.div (by norm_num) (by norm_num),
    show (10 : ℚ) = ((10 : ℕ) : ℚ) by norm_num, show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num,
    padicValRat.of_nat, padicValRat.of_nat, hm10, hm3]; norm_num

private lemma hAwaySum_P6_P3_sub_P4 :
    hAwaySum (divDiffPt (P6_pt ℚ) (P0_pt ℚ)) (divDiffPt (P3_pt ℚ) (P4_pt ℚ)) = log7 (3 : ℚ_[7]) := by
  classical
  let D := divDiffPt (P6_pt ℚ) (P0_pt ℚ)
  let E := divDiffPt (P3_pt ℚ) (P4_pt ℚ)
  have hDE : Disjoint D.1.support E.1.support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with a | b <;>
      rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with c | d
    · have h := ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset a)).symm.trans (Finset.mem_singleton.mp (Finsupp.support_single_subset c)))
      rcases mkPt_eq_iff.mp h with ⟨t, _, h1, h2, _⟩; linarith
    · have h := ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset a)).symm.trans (Finset.mem_singleton.mp (Finsupp.support_single_subset d)))
      rcases mkPt_eq_iff.mp h with ⟨t, _, h1, h2, _⟩; linarith
    · have h := ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset b)).symm.trans (Finset.mem_singleton.mp (Finsupp.support_single_subset c)))
      rcases mkPt_eq_iff.mp h with ⟨t, _, h1, _, h3⟩; linarith
    · have h := ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset b)).symm.trans (Finset.mem_singleton.mp (Finsupp.support_single_subset d)))
      rcases mkPt_eq_iff.mp h with ⟨t, _, h1, _, h3⟩; linarith
  have hI13 : inter13 D E = 0 := inter13_four_rat_pts_zero (P6_pt ℚ) (P0_pt ℚ) (P3_pt ℚ) (P4_pt ℚ)
    (ratPt_red13_ne_of_not_dvd_minor 5 3 2 1 0 1 pt_coords_P6_occ pt_coords_P3_occ (by decide))
    (ratPt_red13_ne_of_not_dvd_minor 5 3 2 1 1 1 pt_coords_P6_occ pt_coords_P4_occ (by decide))
    (ratPt_red13_ne_of_not_dvd_minor 1 0 0 1 0 1 pt_coords_P0_occ pt_coords_P3_occ (by decide))
    (ratPt_red13_ne_of_not_dvd_minor 1 0 0 1 1 1 pt_coords_P0_occ pt_coords_P4_occ (by decide))
  have hIq : ∀ q : ℕ, [Fact q.Prime] → [Fact ((13 : ZMod q) ≠ 0)] → q ≠ 3 → interGood q D E = 0 := by
    intro q _ _ hq3
    refine interGood_four_rat_pts_zero q
      (ratPt_red_ne_of_not_dvd_minor 5 3 2 1 0 1 pt_coords_P6_occ pt_coords_P3_occ q ?_)
      (ratPt_red_ne_of_not_dvd_minor 5 3 2 1 1 1 pt_coords_P6_occ pt_coords_P4_occ q ?_)
      (ratPt_red_ne_of_not_dvd_minor 1 0 0 1 0 1 pt_coords_P0_occ pt_coords_P3_occ q ?_)
      (ratPt_red_ne_of_not_dvd_minor 1 0 0 1 1 1 pt_coords_P0_occ pt_coords_P4_occ q ?_)
    · rintro ⟨_, h2, _⟩
      have h3n : q ∣ 3 := Int.natCast_dvd_natCast.mp (by simpa using h2)
      exact hq3 ((Nat.dvd_prime Nat.prime_three).mp h3n |>.resolve_left (Fact.out : q.Prime).ne_one)
    · rintro ⟨_, _, h3⟩
      have h1n : q ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h3)
      exact (Fact.out : q.Prime).ne_one (Nat.eq_one_of_dvd_one h1n)
    · rintro ⟨_, h2, _⟩
      have h1n : q ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h2)
      exact (Fact.out : q.Prime).ne_one (Nat.eq_one_of_dvd_one h1n)
    · rintro ⟨h1, _, _⟩
      have h1n : q ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
      exact (Fact.out : q.Prime).ne_one (Nat.eq_one_of_dvd_one h1n)
  rw [hAwaySum_eq_hAwayFin hDE (B := 3) fun q hq => by
    unfold interGoodSafe; split_ifs with hp
    · have : Fact q.Prime := ⟨hp.1⟩
      have : Fact ((13 : ZMod q) ≠ 0) := ⟨by
        intro h0; have hd : q ∣ 13 := (ZMod.natCast_eq_zero_iff 13 q).mp h0
        exact hp.2.2 ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hd |>.resolve_left hp.1.ne_one)⟩
      exact hIq q (by omega)
    · rfl]
  unfold hAwayFin; rw [hI13, Int.cast_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hz0 : interGoodSafe 0 D E = 0 := by unfold interGoodSafe; split_ifs with h; exact absurd h.1 Nat.not_prime_zero; rfl
  have hz1 : interGoodSafe 1 D E = 0 := by unfold interGoodSafe; split_ifs with h; exact absurd h.1 Nat.not_prime_one; rfl
  have hz2 : interGoodSafe 2 D E = 0 := by
    unfold interGoodSafe; split_ifs with h
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : Fact ((13 : ZMod 2) ≠ 0) := ⟨zmod2_thirteen_ne⟩
      exact hIq 2 (by omega)
    · rfl
  have hz3 : interGoodSafe 3 D E = 1 := by
    unfold interGoodSafe; split_ifs with h
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have : Fact ((13 : ZMod 3) ≠ 0) := ⟨zmod3_thirteen_ne⟩
      exact interGood_3_P6_P3_sub_P4
    · exfalso; exact h ⟨Nat.prime_three, by omega, by omega⟩
  rw [hz0, hz1, hz2, hz3]; simp

/-- Single prime-3 intersection for `P6`: `hGlob (jEmb P6) (jEmb P3 - jEmb P4) = -h7LocQ7 (baseDiv0Q7 .P6) (baseDiv0Q7 .P3 - baseDiv0Q7 .P4) + log7 3`. -/
lemma hGlob_P6_P3_sub_P4 :
    hGlob (jEmb (P6_pt ℚ)) (jEmb (P3_pt ℚ) - jEmb (P4_pt ℚ)) =
      -h7LocQ7 (baseDiv0Q7 .P6) (baseDiv0Q7 .P3 - baseDiv0Q7 .P4) + log7 (3 : ℚ_[7]) := by
  classical
  let D := divDiffPt (P6_pt ℚ) (P0_pt ℚ)
  let E := divDiffPt (P3_pt ℚ) (P4_pt ℚ)
  have hDE : Disjoint D.1.support E.1.support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with a | b <;>
      rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with c | d
    · have h := ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset a)).symm.trans (Finset.mem_singleton.mp (Finsupp.support_single_subset c)))
      rcases mkPt_eq_iff.mp h with ⟨t, _, h1, h2, _⟩; linarith
    · have h := ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset a)).symm.trans (Finset.mem_singleton.mp (Finsupp.support_single_subset d)))
      rcases mkPt_eq_iff.mp h with ⟨t, _, h1, h2, _⟩; linarith
    · have h := ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset b)).symm.trans (Finset.mem_singleton.mp (Finsupp.support_single_subset c)))
      rcases mkPt_eq_iff.mp h with ⟨t, _, h1, _, h3⟩; linarith
    · have h := ptPlace_injective ℚ ((Finset.mem_singleton.mp (Finsupp.support_single_subset b)).symm.trans (Finset.mem_singleton.mp (Finsupp.support_single_subset d)))
      rcases mkPt_eq_iff.mp h with ⟨t, _, h1, _, h3⟩; linarith
  have hdec := hGlob_eq_decomp (smoothAt13_divDiffPt (P6_pt ℚ) (P0_pt ℚ)) hDE
  rw [mkPic0_divDiffPt, mkPic0_divDiffPt, jEmb_P0_occ, sub_zero, hAwaySum_P6_P3_sub_P4] at hdec
  rw [hdec]; congr 1; congr 1
  change h7LocQ7 (mapDiv0Q7 D) (mapDiv0Q7 E) = _
  rw [mapDiv0Q7_divDiffPt_eq (P6_pt ℚ) (P0_pt ℚ) .P6 .P0 (diskParamPt_rat_zero_occ .P6) (diskParamPt_rat_zero_occ .P0),
    baseDiv0Q7_P0_eq_zero, sub_zero, mapDiv0Q7_divDiffPt_eq (P3_pt ℚ) (P4_pt ℚ) .P3 .P4 (diskParamPt_rat_zero_occ .P3) (diskParamPt_rat_zero_occ .P4)]

/-! ### Exact `trueGlobalQ_i(Q(0))` Formulas for `P1..P6` -/

private lemma hGlob_congr_right {x y1 y2 : Pic0 ℚ} (h : aCoords y1 = aCoords y2) :
    hGlob x y1 = hGlob x y2 := by
  rw [hGlob_eq_aCoords_trueGmat, hGlob_eq_aCoords_trueGmat, h]

private lemma aCoords_P3_rat : aCoords (jEmb (P3_pt ℚ)) = ![-2, -1, 3] := by
  change aCoords (D3_pic0 ℚ) = _; rw [D3_pic0_eq]; funext i
  simp [map_add, map_sub, map_zsmul, aCoords_D1, aCoords_D2, aCoords_D4]; fin_cases i <;> norm_num

private lemma aCoords_P5_rat : aCoords (jEmb (P5_pt ℚ)) = ![2, 2, -4] := by
  change aCoords (D5_pic0 ℚ) = _; rw [D5_pic0_eq]; funext i
  simp [map_add, map_sub, map_zsmul, aCoords_D1, aCoords_D2, aCoords_D4]; fin_cases i <;> norm_num

private lemma aCoords_P6_rat : aCoords (jEmb (P6_pt ℚ)) = ![3, 0, -3] := by
  change aCoords (D6_pic0 ℚ) = _; rw [D6_pic0_eq]; funext i
  simp [map_sub, map_zsmul, aCoords_D1, aCoords_D4]; fin_cases i <;> norm_num

private lemma h7LocQ7_base_add_right {Q : Disk11} {A B : Stage2.Div0 ℚ_[7]}
    (hA : Disjoint (baseDiv0Q7 Q).1.support A.1.support)
    (hB : Disjoint (baseDiv0Q7 Q).1.support B.1.support) :
    h7LocQ7 (baseDiv0Q7 Q) (A + B) = h7LocQ7 (baseDiv0Q7 Q) A + h7LocQ7 (baseDiv0Q7 Q) B := by
  rw [h7LocQ7_symm, h7LocQ7_add_left hA.symm hB.symm, h7LocQ7_symm A, h7LocQ7_symm B]

private lemma h7LocQ7_base_zsmul_right {Q : Disk11} (n : ℤ) {A : Stage2.Div0 ℚ_[7]}
    (hA : Disjoint (baseDiv0Q7 Q).1.support A.1.support) :
    h7LocQ7 (baseDiv0Q7 Q) (n • A) = (n : ℤ_[7]) * h7LocQ7 (baseDiv0Q7 Q) A := by
  rw [h7LocQ7_symm, h7LocQ7_zsmul_left n hA.symm, h7LocQ7_symm A]

lemma disjoint_baseDiv0Q7_baseDiff {Q A B : Disk11} (hAQ : A ≠ Q) (hBQ : B ≠ Q) (hA0 : A ≠ .P0) (hB0 : B ≠ .P0) :
    Disjoint (baseDiv0Q7 Q).1.support (baseDiv0Q7 A - baseDiv0Q7 B).1.support := by
  classical
  have hsub : (baseDiv0Q7 A - baseDiv0Q7 B).1 =
      Finsupp.single (ptPlace (diskParamPt A 0)) 1 - Finsupp.single (ptPlace (diskParamPt B 0)) 1 := by
    change (Finsupp.single (ptPlace (diskParamPt A 0)) 1 - Finsupp.single (Place.inf .P0) 1) -
      (Finsupp.single (ptPlace (diskParamPt B 0)) 1 - Finsupp.single (Place.inf .P0) 1) = _; abel
  rw [hsub, Finset.disjoint_left]; intro v hv1 hv2
  have h1 : v = ptPlace (diskParamPt Q 0) ∨ v = ptPlace (diskParamPt .P0 0) := by
    rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with a | b
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
    · rw [← ptPlace_diskParamPt_inf .P0] at b
      exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
  have h2 : v = ptPlace (diskParamPt A 0) ∨ v = ptPlace (diskParamPt B 0) := by
    rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with a | b
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset a))
    · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset b))
  rcases h1 with rfl | rfl <;> rcases h2 with he | he <;>
    first | exact hAQ (ptPlace_diskParamPt_inj he).1.symm
          | exact hBQ (ptPlace_diskParamPt_inj he).1.symm
          | exact hA0 (ptPlace_diskParamPt_inj he).1.symm
          | exact hB0 (ptPlace_diskParamPt_inj he).1.symm

/-- Exact `trueGlobalQ2(P1)`: `4 * trueGlobalQ2(P1) = -h7LocQ7 (baseDiv0Q7 .P1) (7•(P2-P4) + (P3-P5))`. -/
theorem trueGlobalQ2_P1_eq :
    (4 : ℤ_[7]) * trueGlobalQ2 (aCoordsQ7 (jEmb (diskParamPt .P1 0))) =
      -h7LocQ7 (baseDiv0Q7 .P1) ((7 : ℤ) • (baseDiv0Q7 .P2 - baseDiv0Q7 .P4) +
        (baseDiv0Q7 .P3 - baseDiv0Q7 .P5)) := by
  rw [aCoordsQ7_P1, ← show aCoords (jEmb (P1_pt ℚ)) = ![1, 0, 0] from aCoords_D1, ← hGlob_alpha2_eq]
  have hcl : aCoords ((4 : ℤ) • (alpha2Endo (jEmb (P1_pt ℚ)) + C2_pic0)) =
      aCoords ((7 : ℤ) • (jEmb (P2_pt ℚ) - jEmb (P4_pt ℚ)) + (jEmb (P3_pt ℚ) - jEmb (P5_pt ℚ))) := by
    funext i; simp only [map_add, map_sub, map_zsmul, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul,
      aCoords_alpha2Endo, aCoords_C2, aCoords_P3_rat, aCoords_P5_rat,
      show aCoords (jEmb (P1_pt ℚ)) = ![1, 0, 0] from aCoords_D1,
      show aCoords (jEmb (P2_pt ℚ)) = ![0, 1, 0] from aCoords_D2,
      show aCoords (jEmb (P4_pt ℚ)) = ![0, 0, 1] from aCoords_D4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, A2matInt, T2matInt, Matrix.map_apply]
    fin_cases i <;> norm_num
  have h4 : (4 : ℤ_[7]) * hGlob (jEmb (P1_pt ℚ)) (alpha2Endo (jEmb (P1_pt ℚ)) + C2_pic0) =
      hGlob (jEmb (P1_pt ℚ)) ((4 : ℤ) • (alpha2Endo (jEmb (P1_pt ℚ)) + C2_pic0)) := by
    rw [map_zsmul, zsmul_eq_mul]; rfl
  rw [h4, hGlob_congr_right hcl, map_add, map_zsmul, zsmul_eq_mul,
    hGlob_base_pair_eq_neg_h7LocQ7 .P1 .P2 .P4 (diskParamPt_rat_zero_occ .P1) (diskParamPt_rat_zero_occ .P2) (diskParamPt_rat_zero_occ .P4)
      0 1 0 1 1 0 1 1 1 pt_coords_P1_occ pt_coords_P2_occ pt_coords_P4_occ (by decide) (by decide) (by decide) (by decide),
    hGlob_base_pair_eq_neg_h7LocQ7 .P1 .P3 .P5 (diskParamPt_rat_zero_occ .P1) (diskParamPt_rat_zero_occ .P3) (diskParamPt_rat_zero_occ .P5)
      0 1 0 1 0 1 1 (-1) 1 pt_coords_P1_occ pt_coords_P3_occ pt_coords_P5_occ (by decide) (by decide) (by decide) (by decide)]
  have d1 := disjoint_baseDiv0Q7_baseDiff (Q := .P1) (A := .P2) (B := .P4) (by decide) (by decide) (by decide) (by decide)
  have d2 := disjoint_baseDiv0Q7_baseDiff (Q := .P1) (A := .P3) (B := .P5) (by decide) (by decide) (by decide) (by decide)
  rw [h7LocQ7_base_add_right (Disjoint.mono_right (support_zsmul_subset (7 : ℤ) _) d1) d2,
    h7LocQ7_base_zsmul_right 7 d1]; ring

/-- Exact `trueGlobalQ2(P2)`: `3 * trueGlobalQ2(P2) = -h7LocQ7 (baseDiv0Q7 .P2) ((-17)•(P1-P4) + (-2)•(P3-P5))`. -/
theorem trueGlobalQ2_P2_eq :
    (3 : ℤ_[7]) * trueGlobalQ2 (aCoordsQ7 (jEmb (diskParamPt .P2 0))) =
      -h7LocQ7 (baseDiv0Q7 .P2) ((-17 : ℤ) • (baseDiv0Q7 .P1 - baseDiv0Q7 .P4) +
        (-2 : ℤ) • (baseDiv0Q7 .P3 - baseDiv0Q7 .P5)) := by
  rw [aCoordsQ7_P2, ← show aCoords (jEmb (P2_pt ℚ)) = ![0, 1, 0] from aCoords_D2, ← hGlob_alpha2_eq]
  have hcl : aCoords ((3 : ℤ) • (alpha2Endo (jEmb (P2_pt ℚ)) + C2_pic0)) =
      aCoords ((-17 : ℤ) • (jEmb (P1_pt ℚ) - jEmb (P4_pt ℚ)) + (-2 : ℤ) • (jEmb (P3_pt ℚ) - jEmb (P5_pt ℚ))) := by
    funext i; simp only [map_add, map_sub, map_zsmul, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul,
      aCoords_alpha2Endo, aCoords_C2, aCoords_P3_rat, aCoords_P5_rat,
      show aCoords (jEmb (P1_pt ℚ)) = ![1, 0, 0] from aCoords_D1,
      show aCoords (jEmb (P2_pt ℚ)) = ![0, 1, 0] from aCoords_D2,
      show aCoords (jEmb (P4_pt ℚ)) = ![0, 0, 1] from aCoords_D4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, A2matInt, T2matInt, Matrix.map_apply]
    fin_cases i <;> norm_num
  have h3 : (3 : ℤ_[7]) * hGlob (jEmb (P2_pt ℚ)) (alpha2Endo (jEmb (P2_pt ℚ)) + C2_pic0) =
      hGlob (jEmb (P2_pt ℚ)) ((3 : ℤ) • (alpha2Endo (jEmb (P2_pt ℚ)) + C2_pic0)) := by
    rw [map_zsmul, zsmul_eq_mul]; rfl
  rw [h3, hGlob_congr_right hcl, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
    hGlob_base_pair_eq_neg_h7LocQ7 .P2 .P1 .P4 (diskParamPt_rat_zero_occ .P2) (diskParamPt_rat_zero_occ .P1) (diskParamPt_rat_zero_occ .P4)
      1 1 0 0 1 0 1 1 1 pt_coords_P2_occ pt_coords_P1_occ pt_coords_P4_occ (by decide) (by decide) (by decide) (by decide),
    hGlob_base_pair_eq_neg_h7LocQ7 .P2 .P3 .P5 (diskParamPt_rat_zero_occ .P2) (diskParamPt_rat_zero_occ .P3) (diskParamPt_rat_zero_occ .P5)
      1 1 0 1 0 1 1 (-1) 1 pt_coords_P2_occ pt_coords_P3_occ pt_coords_P5_occ (by decide) (by decide) (by decide) (by decide)]
  have d1 := disjoint_baseDiv0Q7_baseDiff (Q := .P2) (A := .P1) (B := .P4) (by decide) (by decide) (by decide) (by decide)
  have d2 := disjoint_baseDiv0Q7_baseDiff (Q := .P2) (A := .P3) (B := .P5) (by decide) (by decide) (by decide) (by decide)
  rw [h7LocQ7_base_add_right (Disjoint.mono_right (support_zsmul_subset (-17 : ℤ) _) d1)
    (Disjoint.mono_right (support_zsmul_subset (-2 : ℤ) _) d2),
    h7LocQ7_base_zsmul_right (-17) d1, h7LocQ7_base_zsmul_right (-2) d2]; ring

/-- Exact `trueGlobalQ2(P3)`: `trueGlobalQ2(P3) = -h7LocQ7 (baseDiv0Q7 .P3) (8•(P1-P4) + 9•(P2-P4) + 2•(P2-P5))`. -/
theorem trueGlobalQ2_P3_eq :
    trueGlobalQ2 (aCoordsQ7 (jEmb (diskParamPt .P3 0))) =
      -h7LocQ7 (baseDiv0Q7 .P3) ((8 : ℤ) • (baseDiv0Q7 .P1 - baseDiv0Q7 .P4) +
        (9 : ℤ) • (baseDiv0Q7 .P2 - baseDiv0Q7 .P4) + (2 : ℤ) • (baseDiv0Q7 .P2 - baseDiv0Q7 .P5)) := by
  rw [aCoordsQ7_P3, ← aCoords_P3_rat, ← hGlob_alpha2_eq]
  have hcl : aCoords (alpha2Endo (jEmb (P3_pt ℚ)) + C2_pic0) =
      aCoords ((8 : ℤ) • (jEmb (P1_pt ℚ) - jEmb (P4_pt ℚ)) + (9 : ℤ) • (jEmb (P2_pt ℚ) - jEmb (P4_pt ℚ)) +
        (2 : ℤ) • (jEmb (P2_pt ℚ) - jEmb (P5_pt ℚ))) := by
    funext i; simp only [map_add, map_sub, map_zsmul, Pi.add_apply, zsmul_eq_mul,
      aCoords_alpha2Endo, aCoords_C2, aCoords_P3_rat, aCoords_P5_rat,
      show aCoords (jEmb (P1_pt ℚ)) = ![1, 0, 0] from aCoords_D1,
      show aCoords (jEmb (P2_pt ℚ)) = ![0, 1, 0] from aCoords_D2,
      show aCoords (jEmb (P4_pt ℚ)) = ![0, 0, 1] from aCoords_D4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, A2matInt, T2matInt, Matrix.map_apply]
    fin_cases i <;> norm_num
  rw [hGlob_congr_right hcl, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul,
    hGlob_base_pair_eq_neg_h7LocQ7 .P3 .P1 .P4 (diskParamPt_rat_zero_occ .P3) (diskParamPt_rat_zero_occ .P1) (diskParamPt_rat_zero_occ .P4)
      1 0 1 0 1 0 1 1 1 pt_coords_P3_occ pt_coords_P1_occ pt_coords_P4_occ (by decide) (by decide) (by decide) (by decide),
    hGlob_base_pair_eq_neg_h7LocQ7 .P3 .P2 .P4 (diskParamPt_rat_zero_occ .P3) (diskParamPt_rat_zero_occ .P2) (diskParamPt_rat_zero_occ .P4)
      1 0 1 1 1 0 1 1 1 pt_coords_P3_occ pt_coords_P2_occ pt_coords_P4_occ (by decide) (by decide) (by decide) (by decide),
    hGlob_base_pair_eq_neg_h7LocQ7 .P3 .P2 .P5 (diskParamPt_rat_zero_occ .P3) (diskParamPt_rat_zero_occ .P2) (diskParamPt_rat_zero_occ .P5)
      1 0 1 1 1 0 1 (-1) 1 pt_coords_P3_occ pt_coords_P2_occ pt_coords_P5_occ (by decide) (by decide) (by decide) (by decide)]
  have d1 := disjoint_baseDiv0Q7_baseDiff (Q := .P3) (A := .P1) (B := .P4) (by decide) (by decide) (by decide) (by decide)
  have d2 := disjoint_baseDiv0Q7_baseDiff (Q := .P3) (A := .P2) (B := .P4) (by decide) (by decide) (by decide) (by decide)
  have d3 := disjoint_baseDiv0Q7_baseDiff (Q := .P3) (A := .P2) (B := .P5) (by decide) (by decide) (by decide) (by decide)
  have d1' := Disjoint.mono_right (support_zsmul_subset (8 : ℤ) _) d1
  have d2' := Disjoint.mono_right (support_zsmul_subset (9 : ℤ) _) d2
  have d3' := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) d3
  rw [h7LocQ7_base_add_right (disjoint_support_add d1' d2') d3', h7LocQ7_base_add_right d1' d2',
    h7LocQ7_base_zsmul_right 8 d1, h7LocQ7_base_zsmul_right 9 d2, h7LocQ7_base_zsmul_right 2 d3]; ring

/-- Exact `trueGlobalQ1(P4)`: `3 * trueGlobalQ1(P4) = -h7LocQ7 (baseDiv0Q7 .P4) (11•(P1-P2) + (P3-P6))`. -/
theorem trueGlobalQ1_P4_eq :
    (3 : ℤ_[7]) * trueGlobalQ1 (aCoordsQ7 (jEmb (diskParamPt .P4 0))) =
      -h7LocQ7 (baseDiv0Q7 .P4) ((11 : ℤ) • (baseDiv0Q7 .P1 - baseDiv0Q7 .P2) +
        (baseDiv0Q7 .P3 - baseDiv0Q7 .P6)) := by
  rw [aCoordsQ7_P4, ← show aCoords (jEmb (P4_pt ℚ)) = ![0, 0, 1] from aCoords_D4, ← hGlob_alpha1_eq]
  have hcl : aCoords ((3 : ℤ) • (alpha1Endo (jEmb (P4_pt ℚ)) + C1_pic0)) =
      aCoords ((11 : ℤ) • (jEmb (P1_pt ℚ) - jEmb (P2_pt ℚ)) + (jEmb (P3_pt ℚ) - jEmb (P6_pt ℚ))) := by
    funext i; simp only [map_add, map_sub, map_zsmul, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul,
      aCoords_alpha1Endo, aCoords_C1, aCoords_P3_rat, aCoords_P6_rat,
      show aCoords (jEmb (P1_pt ℚ)) = ![1, 0, 0] from aCoords_D1,
      show aCoords (jEmb (P2_pt ℚ)) = ![0, 1, 0] from aCoords_D2,
      show aCoords (jEmb (P4_pt ℚ)) = ![0, 0, 1] from aCoords_D4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, A1matInt, T2matInt, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    fin_cases i <;> norm_num
  have h3 : (3 : ℤ_[7]) * hGlob (jEmb (P4_pt ℚ)) (alpha1Endo (jEmb (P4_pt ℚ)) + C1_pic0) =
      hGlob (jEmb (P4_pt ℚ)) ((3 : ℤ) • (alpha1Endo (jEmb (P4_pt ℚ)) + C1_pic0)) := by
    rw [map_zsmul, zsmul_eq_mul]; rfl
  rw [h3, hGlob_congr_right hcl, map_add, map_zsmul, zsmul_eq_mul,
    hGlob_base_pair_eq_neg_h7LocQ7 .P4 .P1 .P2 (diskParamPt_rat_zero_occ .P4) (diskParamPt_rat_zero_occ .P1) (diskParamPt_rat_zero_occ .P2)
      1 1 1 0 1 0 1 1 0 pt_coords_P4_occ pt_coords_P1_occ pt_coords_P2_occ (by decide) (by decide) (by decide) (by decide),
    hGlob_base_pair_eq_neg_h7LocQ7 .P4 .P3 .P6 (diskParamPt_rat_zero_occ .P4) (diskParamPt_rat_zero_occ .P3) (diskParamPt_rat_zero_occ .P6)
      1 1 1 1 0 1 5 3 2 pt_coords_P4_occ pt_coords_P3_occ pt_coords_P6_occ (by decide) (by decide) (by decide) (by decide)]
  have d1 := disjoint_baseDiv0Q7_baseDiff (Q := .P4) (A := .P1) (B := .P2) (by decide) (by decide) (by decide) (by decide)
  have d2 := disjoint_baseDiv0Q7_baseDiff (Q := .P4) (A := .P3) (B := .P6) (by decide) (by decide) (by decide) (by decide)
  rw [h7LocQ7_base_add_right (Disjoint.mono_right (support_zsmul_subset (11 : ℤ) _) d1) d2,
    h7LocQ7_base_zsmul_right 11 d1]; ring

/-- Exact `trueGlobalQ2(P5)`: `6 * trueGlobalQ2(P5) = -h7LocQ7 (baseDiv0Q7 .P5) ((-23)•(P1-P3) + (-6)•(P1-P6) + (-1)•(P2-P6))`. -/
theorem trueGlobalQ2_P5_eq :
    (6 : ℤ_[7]) * trueGlobalQ2 (aCoordsQ7 (jEmb (diskParamPt .P5 0))) =
      -h7LocQ7 (baseDiv0Q7 .P5) ((-23 : ℤ) • (baseDiv0Q7 .P1 - baseDiv0Q7 .P3) +
        (-6 : ℤ) • (baseDiv0Q7 .P1 - baseDiv0Q7 .P6) + (-1 : ℤ) • (baseDiv0Q7 .P2 - baseDiv0Q7 .P6)) := by
  rw [aCoordsQ7_P5, ← aCoords_P5_rat, ← hGlob_alpha2_eq]
  have hcl : aCoords ((6 : ℤ) • (alpha2Endo (jEmb (P5_pt ℚ)) + C2_pic0)) =
      aCoords ((-23 : ℤ) • (jEmb (P1_pt ℚ) - jEmb (P3_pt ℚ)) + (-6 : ℤ) • (jEmb (P1_pt ℚ) - jEmb (P6_pt ℚ)) +
        (-1 : ℤ) • (jEmb (P2_pt ℚ) - jEmb (P6_pt ℚ))) := by
    funext i; simp only [map_add, map_sub, map_zsmul, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul,
      aCoords_alpha2Endo, aCoords_C2, aCoords_P3_rat, aCoords_P5_rat, aCoords_P6_rat,
      show aCoords (jEmb (P1_pt ℚ)) = ![1, 0, 0] from aCoords_D1,
      show aCoords (jEmb (P2_pt ℚ)) = ![0, 1, 0] from aCoords_D2,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, A2matInt, T2matInt, Matrix.map_apply]
    fin_cases i <;> norm_num
  have h6 : (6 : ℤ_[7]) * hGlob (jEmb (P5_pt ℚ)) (alpha2Endo (jEmb (P5_pt ℚ)) + C2_pic0) =
      hGlob (jEmb (P5_pt ℚ)) ((6 : ℤ) • (alpha2Endo (jEmb (P5_pt ℚ)) + C2_pic0)) := by
    rw [map_zsmul, zsmul_eq_mul]; rfl
  rw [h6, hGlob_congr_right hcl, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul,
    hGlob_base_pair_eq_neg_h7LocQ7 .P5 .P1 .P3 (diskParamPt_rat_zero_occ .P5) (diskParamPt_rat_zero_occ .P1) (diskParamPt_rat_zero_occ .P3)
      1 (-1) 1 0 1 0 1 0 1 pt_coords_P5_occ pt_coords_P1_occ pt_coords_P3_occ (by decide) (by decide) (by decide) (by decide),
    hGlob_base_pair_eq_neg_h7LocQ7 .P5 .P1 .P6 (diskParamPt_rat_zero_occ .P5) (diskParamPt_rat_zero_occ .P1) (diskParamPt_rat_zero_occ .P6)
      1 (-1) 1 0 1 0 5 3 2 pt_coords_P5_occ pt_coords_P1_occ pt_coords_P6_occ (by decide) (by decide) (by decide) (by decide),
    hGlob_base_pair_eq_neg_h7LocQ7 .P5 .P2 .P6 (diskParamPt_rat_zero_occ .P5) (diskParamPt_rat_zero_occ .P2) (diskParamPt_rat_zero_occ .P6)
      1 (-1) 1 1 1 0 5 3 2 pt_coords_P5_occ pt_coords_P2_occ pt_coords_P6_occ (by decide) (by decide) (by decide) (by decide)]
  have d1 := disjoint_baseDiv0Q7_baseDiff (Q := .P5) (A := .P1) (B := .P3) (by decide) (by decide) (by decide) (by decide)
  have d2 := disjoint_baseDiv0Q7_baseDiff (Q := .P5) (A := .P1) (B := .P6) (by decide) (by decide) (by decide) (by decide)
  have d3 := disjoint_baseDiv0Q7_baseDiff (Q := .P5) (A := .P2) (B := .P6) (by decide) (by decide) (by decide) (by decide)
  have d1' := Disjoint.mono_right (support_zsmul_subset (-23 : ℤ) _) d1
  have d2' := Disjoint.mono_right (support_zsmul_subset (-6 : ℤ) _) d2
  have d3' := Disjoint.mono_right (support_zsmul_subset (-1 : ℤ) _) d3
  rw [h7LocQ7_base_add_right (disjoint_support_add d1' d2') d3', h7LocQ7_base_add_right d1' d2',
    h7LocQ7_base_zsmul_right (-23) d1, h7LocQ7_base_zsmul_right (-6) d2, h7LocQ7_base_zsmul_right (-1) d3]; ring

/-- Exact `trueGlobalQ2(P6)`: `trueGlobalQ2(P6) = -h7LocQ7 (baseDiv0Q7 .P6) (4•(P1-P4) + 4•(P3-P4)) + 4 * log7 3`. -/
theorem trueGlobalQ2_P6_eq :
    trueGlobalQ2 (aCoordsQ7 (jEmb (diskParamPt .P6 0))) =
      -h7LocQ7 (baseDiv0Q7 .P6) ((4 : ℤ) • (baseDiv0Q7 .P1 - baseDiv0Q7 .P4) +
        (4 : ℤ) • (baseDiv0Q7 .P3 - baseDiv0Q7 .P4)) + (4 : ℤ_[7]) * log7 (3 : ℚ_[7]) := by
  rw [aCoordsQ7_P6, ← aCoords_P6_rat, ← hGlob_alpha2_eq]
  have hcl : aCoords (alpha2Endo (jEmb (P6_pt ℚ)) + C2_pic0) =
      aCoords ((4 : ℤ) • (jEmb (P1_pt ℚ) - jEmb (P4_pt ℚ)) + (4 : ℤ) • (jEmb (P3_pt ℚ) - jEmb (P4_pt ℚ))) := by
    funext i; simp only [map_add, map_sub, map_zsmul, Pi.add_apply, zsmul_eq_mul,
      aCoords_alpha2Endo, aCoords_C2, aCoords_P3_rat, aCoords_P6_rat,
      show aCoords (jEmb (P1_pt ℚ)) = ![1, 0, 0] from aCoords_D1,
      show aCoords (jEmb (P4_pt ℚ)) = ![0, 0, 1] from aCoords_D4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, A2matInt, T2matInt, Matrix.map_apply]
    fin_cases i <;> norm_num
  rw [hGlob_congr_right hcl, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
    hGlob_base_pair_eq_neg_h7LocQ7 .P6 .P1 .P4 (diskParamPt_rat_zero_occ .P6) (diskParamPt_rat_zero_occ .P1) (diskParamPt_rat_zero_occ .P4)
      5 3 2 0 1 0 1 1 1 pt_coords_P6_occ pt_coords_P1_occ pt_coords_P4_occ (by decide) (by decide) (by decide) (by decide),
    hGlob_P6_P3_sub_P4]
  have d1 := disjoint_baseDiv0Q7_baseDiff (Q := .P6) (A := .P1) (B := .P4) (by decide) (by decide) (by decide) (by decide)
  have d2 := disjoint_baseDiv0Q7_baseDiff (Q := .P6) (A := .P3) (B := .P4) (by decide) (by decide) (by decide) (by decide)
  rw [h7LocQ7_base_add_right (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) d1)
    (Disjoint.mono_right (support_zsmul_subset (4 : ℤ) _) d2),
    h7LocQ7_base_zsmul_right 4 d1, h7LocQ7_base_zsmul_right 4 d2]; ring

/-! ## Section 2: `QcSeries` Tiny Building Blocks (`c 0 = 0`) -/

private lemma divXPowPS_one_X_eval (m : ℤ_[7]) :
    (0 : ℤ_[7]) + m * evalPS (7 * m) (dvd_mul_right 7 m)
      (divXPowPS 1 PowerSeries.X (fun j hj => by
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact PowerSeries.constantCoeff_X)) = m := by
  have h1 : divXPowPS 1 (PowerSeries.X : PowerSeries ℤ_[7]) (fun j hj => by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact PowerSeries.constantCoeff_X) = 1 := by
    ext k; rw [coeff_divXPowPS]; simp [PowerSeries.coeff_X, PowerSeries.coeff_one]
  rw [h1, map_one, mul_one, zero_add]

/-- `m ↦ h7LocQ7 ⟨tinyDiv [(Q, m, 0)], _⟩ baseOffsetQ7` as a `QcSeries` with `c 0 = 0`. -/
noncomputable def qcSeries_tiny_baseOffset_zero (Q : Disk11) :
    QcSeries (fun m => h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ baseOffsetQ7) :=
  (qcSeries_tiny_baseOffset Q 0 PowerSeries.X PowerSeries.constantCoeff_X).cast (by
    funext m; rw [divXPowPS_one_X_eval])

lemma qcSeries_tiny_baseOffset_zero_c0 (Q : Disk11) : (qcSeries_tiny_baseOffset_zero Q).c 0 = 0 := by
  rw [QcSeries.c0_eq_eval_zero]
  have hz : (⟨tinyDiv [(Q, (0 : ℤ_[7]), 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 :=
    Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
  rw [hz, h7LocQ7_zero_left]

/-- `m ↦ h7LocQ7 ⟨tinyDiv [(Q, m, 0)], _⟩ (baseAltQ7 B)` (`B ≠ Q`) as a `QcSeries` with `c 0 = 0`. -/
noncomputable def qcSeries_tiny_baseAlt_zero (Q B : Disk11) (hBQ : B ≠ Q) :
    QcSeries (fun m => h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ (baseAltQ7 B)) :=
  (qcSeries_tiny_baseAlt B Q hBQ.symm 0 PowerSeries.X PowerSeries.constantCoeff_X).cast (by
    funext m; rw [divXPowPS_one_X_eval])

lemma qcSeries_tiny_baseAlt_zero_c0 (Q B : Disk11) (hBQ : B ≠ Q) :
    (qcSeries_tiny_baseAlt_zero Q B hBQ).c 0 = 0 := by
  rw [QcSeries.c0_eq_eval_zero]
  have hz : (⟨tinyDiv [(Q, (0 : ℤ_[7]), 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 :=
    Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
  rw [hz, h7LocQ7_zero_left]

/-- `m ↦ h7LocQ7 ⟨tinyDiv [(Q, m, 0)], _⟩ ⟨tinyDiv [(B, m0, 0)], _⟩` (`B ≠ Q`) as a `QcSeries` with `c 0 = 0`. -/
noncomputable def qcSeries_tiny_tinyDiv1_const (Q B : Disk11) (hBQ : B ≠ Q) (m0 : ℤ_[7]) :
    QcSeries (fun m => h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩) :=
  let gRow : PowerSeries ℤ_[7] :=
    PowerSeries.mk fun i =>
      intPS (PowerSeries.mk fun j => bidiffCoeff Q B hBQ i j) m0 -
      intPS (PowerSeries.mk fun j => bidiffCoeff Q B hBQ i j) 0
  (QcSeries.ofIntPS gRow).cast (by
    funext m
    rw [h7LocQ7_tiny_disk Q m 0 B hBQ m0 0, pairThirdKindAll_eq_doubleIntBidiff]
    change intPS gRow m = intPS gRow m - intPS gRow 0
    rw [intPS_zero, sub_zero])

lemma qcSeries_tiny_tinyDiv1_const_c0 (Q B : Disk11) (hBQ : B ≠ Q) (m0 : ℤ_[7]) :
    (qcSeries_tiny_tinyDiv1_const Q B hBQ m0).c 0 = 0 := by
  rw [QcSeries.c0_eq_eval_zero]
  have hz : (⟨tinyDiv [(Q, (0 : ℤ_[7]), 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 :=
    Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
  rw [hz, h7LocQ7_zero_left]

/-! ## Section 3: Multiplicative Laurent Leading-Term Calculus `HasLeadAt` -/

/-- Exact Laurent leading term of `ptLaurentEmb Q 0 u.val` at `diskParamPt Q 0`. -/
def HasLeadAt (Q : Disk11) (u : (Stage2.QfFuncField ℚ_[7])ˣ) (ord : ℤ) (c : ℚ_[7]) : Prop :=
  c ≠ 0 ∧ (ptLaurentEmb Q 0 u.val).order = ord ∧ (ptLaurentEmb Q 0 u.val).coeff ord = c

private lemma hahn_untop_orderTop {a : HahnSeries ℤ ℚ_[7]} (ha : a ≠ 0) :
    a.orderTop.untop (HahnSeries.orderTop_ne_top.mpr ha) = a.order :=
  WithTop.coe_inj.mp ((WithTop.coe_untop _ _).trans (HahnSeries.order_eq_orderTop_of_ne_zero ha).symm)

private lemma laurent_coeff_order_mul {a b : HahnSeries ℤ ℚ_[7]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).coeff (a.order + b.order) = a.coeff a.order * b.coeff b.order := by
  have hab := mul_ne_zero ha hb
  have h := HahnSeries.leadingCoeff_mul (x := a) (y := b)
  rw [HahnSeries.leadingCoeff_of_ne_zero ha, HahnSeries.leadingCoeff_of_ne_zero hb,
    HahnSeries.leadingCoeff_of_ne_zero hab,
    hahn_untop_orderTop ha, hahn_untop_orderTop hb, hahn_untop_orderTop hab,
    HahnSeries.order_mul ha hb] at h
  exact h

lemma HasLeadAt.one (Q : Disk11) : HasLeadAt Q 1 0 1 := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · change (ptLaurentEmb Q 0 1).order = 0; rw [map_one, HahnSeries.order_one]
  · change (ptLaurentEmb Q 0 1).coeff 0 = 1; rw [map_one, HahnSeries.coeff_one]; simp

lemma HasLeadAt.mul {Q : Disk11} {u v : (Stage2.QfFuncField ℚ_[7])ˣ} {o1 o2 : ℤ} {c1 c2 : ℚ_[7]}
    (h1 : HasLeadAt Q u o1 c1) (h2 : HasLeadAt Q v o2 c2) :
    HasLeadAt Q (u * v) (o1 + o2) (c1 * c2) := by
  have hu : ptLaurentEmb Q 0 u.val ≠ 0 := fun h0 => h1.1 (by rw [← h1.2.2, h0, HahnSeries.coeff_zero])
  have hv : ptLaurentEmb Q 0 v.val ≠ 0 := fun h0 => h2.1 (by rw [← h2.2.2, h0, HahnSeries.coeff_zero])
  refine ⟨mul_ne_zero h1.1 h2.1, ?_, ?_⟩
  · change (ptLaurentEmb Q 0 (u.val * v.val)).order = _
    rw [map_mul, HahnSeries.order_mul hu hv, h1.2.1, h2.2.1]
  · change (ptLaurentEmb Q 0 (u.val * v.val)).coeff _ = _
    rw [map_mul, ← h1.2.1, ← h2.2.1, laurent_coeff_order_mul hu hv, h1.2.1, h2.2.1, h1.2.2, h2.2.2]

lemma HasLeadAt.inv {Q : Disk11} {u : (Stage2.QfFuncField ℚ_[7])ˣ} {o : ℤ} {c : ℚ_[7]}
    (h : HasLeadAt Q u o c) : HasLeadAt Q u⁻¹ (-o) c⁻¹ := by
  have hu : ptLaurentEmb Q 0 u.val ≠ 0 := fun h0 => h.1 (by rw [← h.2.2, h0, HahnSeries.coeff_zero])
  have hui : ptLaurentEmb Q 0 (u⁻¹).val = (ptLaurentEmb Q 0 u.val)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
  have hiu_ne : (ptLaurentEmb Q 0 u.val)⁻¹ ≠ 0 := inv_ne_zero hu
  have hord : (ptLaurentEmb Q 0 (u⁻¹).val).order = -o := by
    rw [hui]
    have hmul := HahnSeries.order_mul hiu_ne hu
    rw [inv_mul_cancel₀ hu, HahnSeries.order_one, h.2.1] at hmul; linarith
  refine ⟨inv_ne_zero h.1, hord, ?_⟩
  have hm := laurent_coeff_order_mul hiu_ne hu
  rw [inv_mul_cancel₀ hu, ← hui, hord, h.2.1, neg_add_cancel, HahnSeries.coeff_one, h.2.2] at hm
  simp only [↓reduceIte] at hm
  exact eq_inv_of_mul_eq_one_left hm.symm

lemma HasLeadAt.div {Q : Disk11} {u v : (Stage2.QfFuncField ℚ_[7])ˣ} {o1 o2 : ℤ} {c1 c2 : ℚ_[7]}
    (h1 : HasLeadAt Q u o1 c1) (h2 : HasLeadAt Q v o2 c2) :
    HasLeadAt Q (u / v) (o1 - o2) (c1 / c2) := by
  rw [div_eq_mul_inv, sub_eq_add_neg, div_eq_mul_inv]; exact h1.mul h2.inv

lemma HasLeadAt.npow {Q : Disk11} {u : (Stage2.QfFuncField ℚ_[7])ˣ} {o : ℤ} {c : ℚ_[7]}
    (h : HasLeadAt Q u o c) : ∀ n : ℕ, HasLeadAt Q (u ^ n) (n * o) (c ^ n)
  | 0 => by simpa using HasLeadAt.one Q
  | n + 1 => by
    rw [pow_succ, pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (h.npow n).mul h

lemma HasLeadAt.zpow {Q : Disk11} {u : (Stage2.QfFuncField ℚ_[7])ˣ} {o : ℤ} {c : ℚ_[7]}
    (h : HasLeadAt Q u o c) : ∀ e : ℤ, HasLeadAt Q (u ^ e) (e * o) (c ^ e)
  | Int.ofNat n => by simpa using h.npow n
  | Int.negSucc n => by
    rw [zpow_negSucc, zpow_negSucc, Int.negSucc_eq, neg_mul]
    simpa [Nat.cast_add, Nat.cast_one] using (h.npow (n + 1)).inv

lemma HasLeadAt.normRes_of_order_zero {Q : Disk11} {u : (Stage2.QfFuncField ℚ_[7])ˣ} {c : ℚ_[7]}
    (h : HasLeadAt Q u 0 c) :
    Stage2.ordAt (Stage2.ptPlace (diskParamPt Q 0)) u = 0 ∧
    Stage2.normRes (Stage2.ptPlace (diskParamPt Q 0)) u.val = c := by
  have hord : Stage2.ordAt (Stage2.ptPlace (diskParamPt Q 0)) u = 0 := by
    rw [ordAt_ptPlace_eq_ptLaurentEmb_order, h.2.1]
  refine ⟨hord, ?_⟩
  rw [normRes_ptPlace_eq_ptLaurentEmb_coeff0 Q 0 u h.2.1, h.2.2]

private lemma ofPowerSeries_order_and_coeff (p : PowerSeries ℚ_[7]) (r : ℕ)
    (hlt : ∀ j < r, PowerSeries.coeff j p = 0) (hne : PowerSeries.coeff r p ≠ 0) :
    let L := HahnSeries.ofPowerSeries ℤ ℚ_[7] p
    L ≠ 0 ∧ L.order = (r : ℤ) ∧ L.coeff (r : ℤ) = PowerSeries.coeff r p := by
  intro L
  have hcr : L.coeff (r : ℤ) = PowerSeries.coeff r p := by simp [L]
  have hneL : L ≠ 0 := fun h0 => hne (by rw [← hcr, h0, HahnSeries.coeff_zero])
  have hle : L.order ≤ (r : ℤ) := HahnSeries.order_le_of_coeff_ne_zero (hcr.symm ▸ hne)
  have hge : (r : ℤ) ≤ L.order := by
    by_contra hlt_ord; push Not at hlt_ord
    have hnz : L.coeff L.order ≠ 0 :=
      HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hneL).symm
    have h0 : L.coeff L.order = 0 := by
      cases hord : L.order with
      | ofNat k =>
        have hk : k < r := Int.ofNat_lt.mp (by rw [← Int.ofNat_eq_natCast, ← hord]; exact hlt_ord)
        simpa [L] using hlt k hk
      | negSucc k =>
        change (HahnSeries.embDomain (OrderEmbedding.ofStrictMono (Nat.cast : ℕ → ℤ) (fun _ _ h => Int.ofNat_lt.mpr h))
          (HahnSeries.toPowerSeries.symm p)).coeff (Int.negSucc k) = 0
        exact HahnSeries.embDomain_of_notMem_range (by rintro ⟨n, hn⟩; change (n : ℤ) = Int.negSucc k at hn; omega)
    exact hnz h0
  exact ⟨hneL, le_antisymm hle hge, hcr⟩

/-- Ring homomorphism `ℚ →+* TruncSerQ N` sending `q` to the constant truncated series `q`. -/
def truncSerQConstHom (N : ℕ) : ℚ →+* TruncSerQ N where
  toFun := TruncSerQ.ofConst N
  map_one' := rfl
  map_mul' a b := by
    apply TruncSerQ.ext; funext i; change (if i.1 = 0 then a * b else 0) =
      ∑ j : Fin (i.1 + 1), (if j.1 = 0 then a else 0) * (if i.1 - j.1 = 0 then b else 0)
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceIte]; symm
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj; have : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.1 = 0
      · simp [hj, hi]
      · simp [hj]
  map_zero' := by apply TruncSerQ.ext; funext i; change (if i.1 = 0 then (0 : ℚ) else 0) = 0; simp
  map_add' a b := by apply TruncSerQ.ext; funext i; change (if i.1 = 0 then a + b else 0) = (if i.1 = 0 then a else 0) + (if i.1 = 0 then b else 0); split_ifs <;> ring

private noncomputable def psQ7ToTruncSerQ7Hom (N : ℕ) : PowerSeries ℚ_[7] →+* TruncSerQ7 N where
  toFun f := ⟨fun i => PowerSeries.coeff i.1 f⟩
  map_one' := by
    apply TruncSerQ7.ext; funext i; change PowerSeries.coeff i.1 (1 : PowerSeries ℚ_[7]) = (TruncSerQ7.ofConst N 1).coeff i
    by_cases h : i.1 = 0 <;> simp [h, PowerSeries.coeff_one, TruncSerQ7.ofConst]
  map_mul' f g := by
    apply TruncSerQ7.ext; funext i; change PowerSeries.coeff i.1 (f * g) = _
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => PowerSeries.coeff r f * PowerSeries.coeff s g),
      ← Fin.sum_univ_eq_sum_range]; rfl
  map_zero' := by apply TruncSerQ7.ext; funext i; simp; rfl
  map_add' f g := by apply TruncSerQ7.ext; funext i; simp; rfl

/-- Extract `HasLeadAt` of a homogeneous form `F : Stage2.V k ℚ` from `TruncSerQ N`! -/
lemma hasLeadAt_of_truncQ {N k : ℕ} (Q : Disk11) (xQ yQ zQ : TruncSerQ N)
    (hQ : toTruncSerQ7Hom N (diskSpec Q).xPS = truncSerQToQ7 N xQ ∧
          toTruncSerQ7Hom N (diskSpec Q).yPS = truncSerQToQ7 N yQ ∧
          toTruncSerQ7Hom N (diskSpec Q).zPS = truncSerQToQ7 N zQ)
    (oZ : ℕ) (hoZ : oZ < N) (cZ : ℚ) (hcZ : cZ ≠ 0)
    (hz_lt : ∀ j : Fin N, j.1 < oZ → zQ.coeff j = 0) (hz_r : zQ.coeff ⟨oZ, hoZ⟩ = cZ)
    (F : Stage2.V k ℚ) (hFQ : Stage2.mapV k (Rat.castHom ℚ_[7]) F ≠ 0)
    (r : ℕ) (hr : r < N) (cF : ℚ) (hcF : cF ≠ 0)
    (hf_lt : ∀ j : Fin N, j.1 < r → (Stage2.evalV k (Stage2.mapV k (truncSerQConstHom N) F) xQ yQ zQ).coeff j = 0)
    (hf_r : (Stage2.evalV k (Stage2.mapV k (truncSerQConstHom N) F) xQ yQ zQ).coeff ⟨r, hr⟩ = cF) :
    HasLeadAt Q (Stage2.toFuncFieldUnit k (Stage2.mapV k (Rat.castHom ℚ_[7]) F) hFQ)
      ((r : ℤ) - (k : ℤ) * (oZ : ℤ)) ((cF : ℚ_[7]) / (cZ : ℚ_[7]) ^ k) := by
  let xPS7 := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (diskSpec Q).xPS
  let yPS7 := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (diskSpec Q).yPS
  let zPS7 := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (diskSpec Q).zPS
  let pF : PowerSeries ℚ_[7] := Stage2.evalV k (Stage2.mapV k PowerSeries.C (Stage2.mapV k (Rat.castHom ℚ_[7]) F)) xPS7 yPS7 zPS7
  have htrunc_z : ∀ j : Fin N, PowerSeries.coeff j.1 zPS7 = ((zQ.coeff j : ℚ) : ℚ_[7]) := fun j => by
    have h := congrArg (fun s : TruncSerQ7 N => s.coeff j) hQ.2.2
    simpa [zPS7, toTruncSerQ7Hom, truncSerQToQ7] using h
  have htrunc_F : ∀ j : Fin N, PowerSeries.coeff j.1 pF =
      (((Stage2.evalV k (Stage2.mapV k (truncSerQConstHom N) F) xQ yQ zQ).coeff j : ℚ) : ℚ_[7]) := fun j => by
    have hφx : psQ7ToTruncSerQ7Hom N xPS7 = truncSerQToQ7 N xQ := by apply TruncSerQ7.ext; funext i; exact congrArg (fun s : TruncSerQ7 N => s.coeff i) hQ.1
    have hφy : psQ7ToTruncSerQ7Hom N yPS7 = truncSerQToQ7 N yQ := by apply TruncSerQ7.ext; funext i; exact congrArg (fun s : TruncSerQ7 N => s.coeff i) hQ.2.1
    have hφz : psQ7ToTruncSerQ7Hom N zPS7 = truncSerQToQ7 N zQ := by apply TruncSerQ7.ext; funext i; exact congrArg (fun s : TruncSerQ7 N => s.coeff i) hQ.2.2
    have hmap : psQ7ToTruncSerQ7Hom N pF = truncSerQToQ7 N (Stage2.evalV k (Stage2.mapV k (truncSerQConstHom N) F) xQ yQ zQ) := by
      dsimp only [pF]
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hφx, hφy, hφz]
      congr 1; funext e; apply TruncSerQ7.ext; funext i
      change PowerSeries.coeff i.1 (PowerSeries.C ((F e : ℚ) : ℚ_[7])) =
        (((if i.1 = 0 then F e else 0 : ℚ) : ℚ_[7]))
      rw [PowerSeries.coeff_C]; split_ifs <;> simp
    exact congrArg (fun s : TruncSerQ7 N => s.coeff j) hmap
  have hF_lt : ∀ j < r, PowerSeries.coeff j pF = 0 := fun j hj => by
    rw [htrunc_F ⟨j, by omega⟩, hf_lt ⟨j, by omega⟩ hj, Rat.cast_zero]
  have hF_r : PowerSeries.coeff r pF = (cF : ℚ_[7]) := by rw [htrunc_F ⟨r, hr⟩, hf_r]
  have hZ_lt : ∀ j < oZ, PowerSeries.coeff j zPS7 = 0 := fun j hj => by
    rw [htrunc_z ⟨j, by omega⟩, hz_lt ⟨j, by omega⟩ hj, Rat.cast_zero]
  have hZ_r : PowerSeries.coeff oZ zPS7 = (cZ : ℚ_[7]) := by rw [htrunc_z ⟨oZ, hoZ⟩, hz_r]
  have hcF7 : (cF : ℚ_[7]) ≠ 0 := Rat.cast_ne_zero.mpr hcF
  have hcZ7 : (cZ : ℚ_[7]) ≠ 0 := Rat.cast_ne_zero.mpr hcZ
  rcases ofPowerSeries_order_and_coeff pF r hF_lt (hF_r.symm ▸ hcF7) with ⟨hLF_ne, hLF_ord, hLF_c⟩
  rcases ofPowerSeries_order_and_coeff zPS7 oZ hZ_lt (hZ_r.symm ▸ hcZ7) with ⟨hLZ_ne, hLZ_ord, hLZ_c⟩
  have hLZk : ∀ m : ℕ, (HahnSeries.ofPowerSeries ℤ ℚ_[7] zPS7) ^ m ≠ 0 ∧
      ((HahnSeries.ofPowerSeries ℤ ℚ_[7] zPS7) ^ m).order = (m : ℤ) * (oZ : ℤ) ∧
      ((HahnSeries.ofPowerSeries ℤ ℚ_[7] zPS7) ^ m).coeff ((m : ℤ) * (oZ : ℤ)) = (cZ : ℚ_[7]) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      refine ⟨pow_ne_zero _ hLZ_ne, ?_, ?_⟩
      · rw [pow_succ, HahnSeries.order_mul ih.1 hLZ_ne, ih.2.1, hLZ_ord]; push_cast; ring
      · rw [pow_succ, show ((m + 1 : ℕ) : ℤ) * (oZ : ℤ) = ((HahnSeries.ofPowerSeries ℤ ℚ_[7] zPS7) ^ m).order +
            (HahnSeries.ofPowerSeries ℤ ℚ_[7] zPS7).order by rw [ih.2.1, hLZ_ord]; push_cast; ring,
          laurent_coeff_order_mul ih.1 hLZ_ne, ih.2.1, hLZ_ord, ih.2.2, hLZ_c, hZ_r, pow_succ]
  rcases hLZk k with ⟨hLZk_ne, hLZk_ord, hLZk_c⟩
  have hemb : ptLaurentEmb Q 0 (Stage2.toFuncFieldUnit k (Stage2.mapV k (Rat.castHom ℚ_[7]) F) hFQ).val =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] pF / (HahnSeries.ofPowerSeries ℤ ℚ_[7] zPS7) ^ k := by
    change ptLaurentEmb Q 0 (Stage2.toFuncField k _) = _
    rw [ptLaurentEmb_toFuncField, shiftPS_zero, shiftPS_zero, shiftPS_zero]
  have hdiv_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7] pF / (HahnSeries.ofPowerSeries ℤ ℚ_[7] zPS7) ^ k ≠ 0 :=
    div_ne_zero hLF_ne hLZk_ne
  have hdiv_ord : (HahnSeries.ofPowerSeries ℤ ℚ_[7] pF / (HahnSeries.ofPowerSeries ℤ ℚ_[7] zPS7) ^ k).order =
      (r : ℤ) - (k : ℤ) * (oZ : ℤ) := by
    have hm := HahnSeries.order_mul hdiv_ne hLZk_ne
    rw [div_mul_cancel₀ _ hLZk_ne, hLF_ord, hLZk_ord] at hm; linarith
  refine ⟨div_ne_zero hcF7 (pow_ne_zero k hcZ7), by rw [hemb, hdiv_ord], ?_⟩
  rw [hemb]
  have hm := laurent_coeff_order_mul hdiv_ne hLZk_ne
  rw [div_mul_cancel₀ _ hLZk_ne, hdiv_ord, hLZk_ord, sub_add_cancel, hLF_c, hF_r, hLZk_c] at hm
  exact eq_div_of_mul_eq (pow_ne_zero k hcZ7) hm.symm

/-- Combine `HasLeadAt Q u 0 cQ` and `HasLeadAt .P0 u 0 c0` into `h7LocQ7 (baseDiv0Q7 Q) (divFunc u) = log7 (cQ / c0)`. -/
lemma h7LocQ7_baseDiv0_divFunc_of_hasLeadAt (Q : Disk11) (u : (Stage2.QfFuncField ℚ_[7])ˣ) (cQ c0 : ℚ_[7])
    (hQ : HasLeadAt Q u 0 cQ) (h0 : HasLeadAt .P0 u 0 c0) :
    Disjoint (Stage2.divFuncRaw u).support (baseDiv0Q7 Q).1.support ∧
    h7LocQ7 (baseDiv0Q7 Q) (Stage2.divFunc u) = log7 (cQ / c0) := by
  rcases hQ.normRes_of_order_zero with ⟨hordQ, hnrQ⟩
  rcases h0.normRes_of_order_zero with ⟨hord0', hnr0'⟩
  have hp0 : Stage2.ptPlace (diskParamPt .P0 0) = Stage2.Place.inf .P0 := ptPlace_diskParamPt_inf .P0
  rw [hp0] at hord0' hnr0'
  have h := h7LocQ7_ptDiv0_divFunc_of_normRes Q 0 u hordQ hord0'
  rw [hnrQ, hnr0'] at h
  exact h

/-! ## Section 4: Extra `TruncSerQ` Coords, General-Degree `pt_le_divHom_truncN_d`, & `ord ≥ 2` -/

private lemma toTruncSerQ7_lin_eq_occ {N : ℕ} (c : ℤ_[7]) (p0 : ℚ) (h : (p0 : ℚ_[7]) = (c : ℚ_[7])) :
    toTruncSerQ7Hom N (PowerSeries.C c + PowerSeries.X) = truncSerQToQ7 N (TruncSerQ.lin N p0) := by
  apply TruncSerQ7.ext; funext i; change ((PowerSeries.coeff i.1 (PowerSeries.C c + PowerSeries.X) : ℤ_[7]) : ℚ_[7]) = _
  rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  by_cases h0 : i.1 = 0
  · simp [h0, truncSerQToQ7, TruncSerQ.lin, h]
  · by_cases h1 : i.1 = 1 <;> simp [h0, h1, truncSerQToQ7, TruncSerQ.lin]

def wQ3_P3 : TruncSerQ 3 := ⟨![1, 1 / 2, 1 / 2]⟩
def wQ5_P4 : TruncSerQ 5 := ⟨![1, 2, 1, 0, 2]⟩

lemma toTruncSerQ7_P3_3 :
    toTruncSerQ7Hom 3 (diskSpec .P3).xPS = truncSerQToQ7 3 1 ∧
    toTruncSerQ7Hom 3 (diskSpec .P3).yPS = truncSerQToQ7 3 (TruncSerQ.lin 3 0) ∧
    toTruncSerQ7Hom 3 (diskSpec .P3).zPS = truncSerQToQ7 3 wQ3_P3 :=
  ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW],
   toTruncSerQ7_lin_eq_occ _ 0 (by simp [diskSpec]),
   toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 3) (diskSpec .P3) 0 wQ3_P3
     (by simp [wQ3_P3, diskSpec, DiskSpec.w0]) (by dsimp only [diskSpec]; decide +kernel) (by simp [diskSpec])⟩

lemma toTruncSerQ7_P4_5 :
    toTruncSerQ7Hom 5 (diskSpec .P4).xPS = truncSerQToQ7 5 1 ∧
    toTruncSerQ7Hom 5 (diskSpec .P4).yPS = truncSerQToQ7 5 (TruncSerQ.lin 5 1) ∧
    toTruncSerQ7Hom 5 (diskSpec .P4).zPS = truncSerQToQ7 5 wQ5_P4 :=
  ⟨by simp [diskSpec, DiskSpec.xPS, DiskSpec.coordsFromW],
   toTruncSerQ7_lin_eq_occ _ 1 (by simp [diskSpec]),
   toTruncSerQ7_implicitPS_eq_rat (by omega : 0 < 5) (diskSpec .P4) 1 wQ5_P4
     (by simp [wQ5_P4, diskSpec, DiskSpec.w0]) (by dsimp only [diskSpec]; decide +kernel) (by simp [diskSpec])⟩

/-- General-degree `d` fixed-point vanishing lemma via `TruncSerQ N`. -/
lemma pt_le_divHom_truncN_d {d N : ℕ} (B : Disk11) (k : ℕ) (hk : k ≤ N) (xQ yQ zQ : TruncSerQ N)
    (hB : toTruncSerQ7Hom N (diskSpec B).xPS = truncSerQToQ7 N xQ ∧
          toTruncSerQ7Hom N (diskSpec B).yPS = truncSerQToQ7 N yQ ∧
          toTruncSerQ7Hom N (diskSpec B).zPS = truncSerQToQ7 N zQ)
    (f : Stage2.V d ℤ)
    (hfQ : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV d (Int.castRingHom ℤ_[7]) f) ≠ 0)
    (hvan : ∀ j : Fin N, j.1 < k →
      (Stage2.evalV d (Stage2.mapV d (Int.castRingHom (TruncSerQ N)) f) xQ yQ zQ).coeff j = 0) :
    (k : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt B 0)) 1 ≤
      Stage2.divHom d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV d (Int.castRingHom ℤ_[7]) f)) hfQ := by
  refine pt_smul_le_divHom_of_ps_van d k B 0 _ hfQ fun j hj => ?_
  rw [shiftPS_zero]
  apply PadicInt.coe_eq_zero.mp
  change (toTruncSerQ7Hom N (evalV_PS d (Stage2.mapV d (Int.castRingHom ℤ_[7]) f) B)).coeff ⟨j, by omega⟩ = 0
  have heq : toTruncSerQ7Hom N (evalV_PS d (Stage2.mapV d (Int.castRingHom ℤ_[7]) f) B) =
      truncSerQToQ7 N (Stage2.evalV d (Stage2.mapV d (Int.castRingHom (TruncSerQ N)) f) xQ yQ zQ) := by
    rw [evalV_PS, Stage2.mapV_evalV, Stage2.mapV_evalV, hB.1, hB.2.1, hB.2.2]
    congr 1; funext e; simp only [Stage2.mapV, eq_intCast]
    change toTruncSerQ7Hom N ((PowerSeries.C (R := ℤ_[7])) ((f e : ℤ) : ℤ_[7])) = _
    rw [map_intCast (PowerSeries.C (R := ℤ_[7])) (f e), map_intCast, map_intCast]
  rw [heq]; change ((_ : ℚ) : ℚ_[7]) = 0; rw [hvan ⟨j, by omega⟩ hj, Rat.cast_zero]

/-- Mapped `ℚ_[7]` divisor identities for `Z, Y^2 - XZ, X - Z, X - Y - Z` in terms of `diskParamPt P0..P6 0`. -/
lemma divHom_Z_Q7_occ (hZ : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 ≠ 0) :
    Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineZ_V1) hZ =
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 := by
  rw [← Stage2.mapDiv_divHom (Rat.castHom ℚ_[7]) certLineZ_V1 certLineZ_ne_zero_occ, divHom_certLineZ]
  rw [H_Z, ← ptPlace_P0, ← ptPlace_P1, ← ptPlace_P2]
  simp only [map_add, map_nsmul, mapDiv_ptPlace, ← diskParamPt_rat_zero_occ .P0,
    ← diskParamPt_rat_zero_occ .P1, ← diskParamPt_rat_zero_occ .P2]; ext v; simp

lemma divHom_Y2mXZ_Q7_occ (hY : Stage2.mapV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 ≠ 0) :
    Stage2.divHom 2 (Stage2.mapV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2) hY =
      (3 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P0 0)) 1 +
      (4 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 := by
  rw [← Stage2.mapDiv_divHom (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 certConicY2mXZ_ne_zero_occ, divHom_certConicY2mXZ]
  simp only [map_add, map_zsmul, mapDiv_ptPlace, ← diskParamPt_rat_zero_occ .P0,
    ← diskParamPt_rat_zero_occ .P4, ← diskParamPt_rat_zero_occ .P5]

lemma divHom_XmZ_Q7_occ (hX : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0) :
    Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1) hX =
      Finsupp.single (Stage2.ptPlace (diskParamPt .P1 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P4 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P5 0)) 1 := by
  rw [← Stage2.mapDiv_divHom (Rat.castHom ℚ_[7]) certLineXmZ_V1 certLineXmZ_ne_zero_occ, divHom_certLineXmZ]
  simp only [map_add, mapDiv_ptPlace, ← diskParamPt_rat_zero_occ .P1, ← diskParamPt_rat_zero_occ .P3,
    ← diskParamPt_rat_zero_occ .P4, ← diskParamPt_rat_zero_occ .P5]

lemma divHom_XmYmZ_Q7_occ (hX : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 ≠ 0) :
    Stage2.divHom 1 (Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1) hX =
      (2 : ℤ) • Finsupp.single (Stage2.ptPlace (diskParamPt .P2 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P3 0)) 1 +
      Finsupp.single (Stage2.ptPlace (diskParamPt .P6 0)) 1 := by
  rw [← Stage2.mapDiv_divHom (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 certLineXmYmZ_ne_zero_occ, divHom_certLineXmYmZ]
  simp only [map_add, map_zsmul, mapDiv_ptPlace, ← diskParamPt_rat_zero_occ .P2, ← diskParamPt_rat_zero_occ .P3,
    ← diskParamPt_rat_zero_occ .P6]

/-- Universal order `≥ 2` criterion at a geometric point `P = (1, y0, z0)` on `Q_f(K)`:
if `F ∈ V 3 K` splits as `c * X^2 * Ltan + (a1 u^2 + a2 u v + a3 v^2) * X + (b1 u^3 + b2 u^2 v + b3 u v^2 + b4 v^3)`
where `u = Y - y0 X`, `v = Z - z0 X`, and `Ltan = tanLineV1 P`, then `2 ≤ divHom 3 F (ptPlace P)`. -/
theorem divHom_v3_ord_ge_two_of_decomp {K : Type*} [Field K] [CharZero K] [Fact ((13 : K) ≠ 0)]
    {y0 z0 : K} (hQ : qfPoly 1 y0 z0 = 0)
    (F : Stage2.V 3 K) (hF : F ≠ 0)
    (c a1 a2 a3 b1 b2 b3 b4 : K)
    (hdecomp :
      let Lx : Stage2.V 1 K := Stage2.linFormV1 1 0 0
      let Lu : Stage2.V 1 K := Stage2.linFormV1 (-y0) 1 0
      let Lv : Stage2.V 1 K := Stage2.linFormV1 (-z0) 0 1
      let Lt : Stage2.V 1 K := Stage2.linFormV1 (qfDx 1 y0 z0) (qfDy 1 y0 z0) (qfDz 1 y0 z0)
      F = c • Stage2.mulV 1 2 Lx (Stage2.mulV 1 1 Lx Lt) +
          a1 • Stage2.mulV 1 2 Lx (Stage2.mulV 1 1 Lu Lu) +
          a2 • Stage2.mulV 1 2 Lx (Stage2.mulV 1 1 Lu Lv) +
          a3 • Stage2.mulV 1 2 Lx (Stage2.mulV 1 1 Lv Lv) +
          b1 • Stage2.mulV 1 2 Lu (Stage2.mulV 1 1 Lu Lu) +
          b2 • Stage2.mulV 1 2 Lu (Stage2.mulV 1 1 Lu Lv) +
          b3 • Stage2.mulV 1 2 Lu (Stage2.mulV 1 1 Lv Lv) +
          b4 • Stage2.mulV 1 2 Lv (Stage2.mulV 1 1 Lv Lv)) :
    (2 : ℤ) ≤ Stage2.divHom 3 F hF (Stage2.ptPlace (Stage2.mkPt 1 y0 z0 (Or.inl one_ne_zero) hQ)) := by
  let P := Stage2.mkPt 1 y0 z0 (Or.inl one_ne_zero) hQ
  let Lx : Stage2.V 1 K := Stage2.linFormV1 1 0 0
  let Lu : Stage2.V 1 K := Stage2.linFormV1 (-y0) 1 0
  let Lv : Stage2.V 1 K := Stage2.linFormV1 (-z0) 0 1
  let Lt : Stage2.V 1 K := Stage2.linFormV1 (qfDx 1 y0 z0) (qfDy 1 y0 z0) (qfDz 1 y0 z0)
  have hLx_ne : Lx ≠ 0 := fun h0 => by
    have h := Stage2.evalV_linFormV1 (1 : K) 0 0 1 y0 z0 hQ; rw [show Stage2.linFormV1 (1 : K) 0 0 = Lx from rfl, h0, Stage2.evalV_zero] at h; norm_num at h
  have hLx2_ne : Stage2.mulV 1 1 Lx Lx ≠ 0 := Stage2.mulV_ne_zero hLx_ne hLx_ne
  have hLx3_ne : Stage2.mulV 1 2 Lx (Stage2.mulV 1 1 Lx Lx) ≠ 0 := Stage2.mulV_ne_zero hLx_ne hLx2_ne
  have hLx_ord : Stage2.divHom 1 Lx hLx_ne (Stage2.ptPlace P) = 0 :=
    le_antisymm (not_lt.mp ((Stage2.divHom_ptPlace_pos_iff 1 Lx hLx_ne 1 y0 z0 (Or.inl one_ne_zero) hQ).not.mpr
      (by rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ]; norm_num))) (Stage2.divHom_nonneg 1 _ _ _)
  have hLu_ge1 : ∀ h : Lu ≠ 0, (1 : ℤ) ≤ Stage2.divHom 1 Lu h (Stage2.ptPlace P) := fun h => by
    have hp : (0 : ℤ) < Stage2.divHom 1 Lu h (Stage2.ptPlace P) :=
      (Stage2.divHom_ptPlace_pos_iff 1 Lu h 1 y0 z0 (Or.inl one_ne_zero) hQ).mpr
        (by rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ]; ring)
    omega
  have hLv_ge1 : ∀ h : Lv ≠ 0, (1 : ℤ) ≤ Stage2.divHom 1 Lv h (Stage2.ptPlace P) := fun h => by
    have hp : (0 : ℤ) < Stage2.divHom 1 Lv h (Stage2.ptPlace P) :=
      (Stage2.divHom_ptPlace_pos_iff 1 Lv h 1 y0 z0 (Or.inl one_ne_zero) hQ).mpr
        (by rw [Stage2.evalV_linFormV1 _ _ _ _ _ _ hQ]; ring)
    omega
  have hLt_ge2 : ∀ h : Lt ≠ 0, (2 : ℤ) ≤ Stage2.divHom 1 Lt h (Stage2.ptPlace P) := fun h => by
    rw [← divHom_tanLineV1_eq (Or.inl one_ne_zero) hQ h]; exact tanLine_ord_ge_two P
  have hdiv_Lx3 : Stage2.divHom 3 (Stage2.mulV 1 2 Lx (Stage2.mulV 1 1 Lx Lx)) hLx3_ne (Stage2.ptPlace P) = 0 := by
    rw [Stage2.divHom_mulV 1 2 Lx _ hLx_ne hLx2_ne, Stage2.divHom_mulV 1 1 Lx Lx hLx_ne hLx_ne]; simp [hLx_ord]
  have hterm_ge2 : ∀ (s : K) (G : Stage2.V 3 K), (∀ hG : G ≠ 0, (2 : ℤ) ≤ Stage2.divHom 3 G hG (Stage2.ptPlace P)) →
      Stage2.HasOrdGe (Stage2.ptPlace P) (Stage2.toFuncField 3 (s • G) / Stage2.toFuncField 3 (Stage2.mulV 1 2 Lx (Stage2.mulV 1 1 Lx Lx))) 2 := by
    intro s G hG
    by_cases hs : s = 0
    · subst hs; simp only [zero_smul, map_zero, zero_div]; exact Stage2.HasOrdGe.zero _ _
    · by_cases hG0 : G = 0
      · subst hG0; simp only [smul_zero, map_zero, zero_div]; exact Stage2.HasOrdGe.zero _ _
      · have hsG : s • G ≠ 0 := smul_ne_zero hs hG0
        let u := Stage2.toFuncFieldUnit 3 (s • G) hsG / Stage2.toFuncFieldUnit 3 (Stage2.mulV 1 2 Lx (Stage2.mulV 1 1 Lx Lx)) hLx3_ne
        have hu_ord : Stage2.ordAt (Stage2.ptPlace P) u = Stage2.divHom 3 G hG0 (Stage2.ptPlace P) := by
          have h1 := congrFun (congrArg DFunLike.coe (Stage2.divHomRatio_val 3 (s • G) _ hsG hLx3_ne)) (Stage2.ptPlace P)
          change Stage2.ordAt _ u = _ at h1
          rw [h1, Finsupp.sub_apply, Stage2.divHom_smul 3 hs hG0, hdiv_Lx3, sub_zero]
        exact fun hx => by
          have heq : Units.mk0 _ hx = u := Units.ext rfl
          rw [heq, hu_ord]; exact hG hG0
  have hmul3_ge2 : ∀ (A B C : Stage2.V 1 K),
      (∀ hA : A ≠ 0, ∀ hB : B ≠ 0, ∀ hC : C ≠ 0,
        (2 : ℤ) ≤ Stage2.divHom 1 A hA (Stage2.ptPlace P) + Stage2.divHom 1 B hB (Stage2.ptPlace P) +
          Stage2.divHom 1 C hC (Stage2.ptPlace P)) →
      ∀ hM : Stage2.mulV 1 2 A (Stage2.mulV 1 1 B C) ≠ 0,
        (2 : ℤ) ≤ Stage2.divHom 3 (Stage2.mulV 1 2 A (Stage2.mulV 1 1 B C)) hM (Stage2.ptPlace P) := by
    intro A B C hsum hM
    have hA : A ≠ 0 := fun h0 => hM (by simp [h0])
    have hBC : Stage2.mulV 1 1 B C ≠ 0 := fun h0 => hM (by simp [h0])
    have hB : B ≠ 0 := fun h0 => hBC (by simp [h0])
    have hC : C ≠ 0 := fun h0 => hBC (by simp [h0])
    rw [Stage2.divHom_mulV 1 2 A _ hA hBC, Stage2.divHom_mulV 1 1 B C hB hC]
    simp only [Finsupp.add_apply]; linarith [hsum hA hB hC]
  have hF_ord : Stage2.HasOrdGe (Stage2.ptPlace P)
      (Stage2.toFuncField 3 F / Stage2.toFuncField 3 (Stage2.mulV 1 2 Lx (Stage2.mulV 1 1 Lx Lx))) 2 := by
    rw [hdecomp]
    simp only [map_add, add_div]
    refine (((((((hterm_ge2 c _ (hmul3_ge2 Lx Lx Lt fun _ _ hLt => by linarith [hLx_ord, hLt_ge2 hLt])).add
      (hterm_ge2 a1 _ (hmul3_ge2 Lx Lu Lu fun _ h1 h2 => by linarith [hLx_ord, hLu_ge1 h1, hLu_ge1 h2]))).add
      (hterm_ge2 a2 _ (hmul3_ge2 Lx Lu Lv fun _ h1 h2 => by linarith [hLx_ord, hLu_ge1 h1, hLv_ge1 h2]))).add
      (hterm_ge2 a3 _ (hmul3_ge2 Lx Lv Lv fun _ h1 h2 => by linarith [hLx_ord, hLv_ge1 h1, hLv_ge1 h2]))).add
      (hterm_ge2 b1 _ (hmul3_ge2 Lu Lu Lu fun h1 h2 h3 => by linarith [hLu_ge1 h1, hLu_ge1 h2, hLu_ge1 h3]))).add
      (hterm_ge2 b2 _ (hmul3_ge2 Lu Lu Lv fun h1 h2 h3 => by linarith [hLu_ge1 h1, hLu_ge1 h2, hLv_ge1 h3]))).add
      (hterm_ge2 b3 _ (hmul3_ge2 Lu Lv Lv fun h1 h2 h3 => by linarith [hLu_ge1 h1, hLv_ge1 h2, hLv_ge1 h3]))).add
      (hterm_ge2 b4 _ (hmul3_ge2 Lv Lv Lv fun h1 h2 h3 => by linarith [hLv_ge1 h1, hLv_ge1 h2, hLv_ge1 h3]))
  let uF := Stage2.toFuncFieldUnit 3 F hF / Stage2.toFuncFieldUnit 3 (Stage2.mulV 1 2 Lx (Stage2.mulV 1 1 Lx Lx)) hLx3_ne
  have hord_uF : (2 : ℤ) ≤ Stage2.ordAt (Stage2.ptPlace P) uF := by
    have h := hF_ord uF.ne_zero
    have huF : Units.mk0 (Stage2.toFuncField 3 F / Stage2.toFuncField 3 (Stage2.mulV 1 2 Lx (Stage2.mulV 1 1 Lx Lx))) uF.ne_zero = uF :=
      Units.ext rfl
    rwa [huF] at h
  have h1 := congrFun (congrArg DFunLike.coe (Stage2.divHomRatio_val 3 F _ hF hLx3_ne)) (Stage2.ptPlace P)
  change Stage2.ordAt _ uF = _ at h1
  rw [h1, Finsupp.sub_apply, hdiv_Lx3, sub_zero] at hord_uF
  exact hord_uF

end BdmtvSplitCartan13.Stage4

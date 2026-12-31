import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimThirdKindCore

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination: Global Third-Kind Height Theorem for `D₁, D₂, D₄`

Proves that for every Mordell–Weil basis divisor `D_k` (`k ∈ Fin 3`), every disk `Q ∉ {P0, basisDisk k}`,
and every `m : ℤ_[7]`:
  `h7LocQ7 (tinyDiv [(Q, m, 0)]) (basisDiv0Q7 k) = intPS (nuPullPS k Q hQ) m + ∑ i, alphaBasis k i * intOmega Q i m`
and certifies the exact mod-`7^4` values `alphaBasis4 = ![![1126, 1316, 1755], ![598, 809, 951], ![2024, 810, 152]]`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical Matrix

private noncomputable def basisTinyAList : Fin 3 → List (Disk11 × ℤ_[7] × ℤ_[7])
  | 0 => [(.P1, 0, chainResultD1.mA0), (.P2, 0, chainResultD1.mA1), (.P3, 0, chainResultD1.mA2)]
  | 1 => [(.P1, 0, chainResultD2.mA0), (.P2, 0, chainResultD2.mA1), (.P3, 0, chainResultD2.mA2)]
  | 2 => [(.P1, 0, chainResultD4.mA0), (.P2, 0, chainResultD4.mA1), (.P3, 0, chainResultD4.mA2)]

private noncomputable def basisTinyBList : Fin 3 → List (Disk11 × ℤ_[7] × ℤ_[7])
  | 0 => [(.V0, 0, chainResultD1.mB0), (.V1, 0, chainResultD1.mB1), (.V2, 0, chainResultD1.mB2)]
  | 1 => [(.V0, 0, chainResultD2.mB0), (.V1, 0, chainResultD2.mB1), (.V2, 0, chainResultD2.mB2)]
  | 2 => [(.V0, 0, chainResultD4.mB0), (.V1, 0, chainResultD4.mB1), (.V2, 0, chainResultD4.mB2)]

private noncomputable def basisUnitA (k : Fin 3) : (Stage2.QfFuncField ℚ_[7])ˣ :=
  uL10Q7 ^ (659 : ℕ) * match k with
    | 0 => chainResultD1.uChainA | 1 => chainResultD2.uChainA | 2 => chainResultD4.uChainA

private noncomputable def basisUnitB (k : Fin 3) : (Stage2.QfFuncField ℚ_[7])ˣ :=
  uL10Q7 ^ (659 : ℕ) * match k with
    | 0 => chainResultD1.uChainB | 1 => chainResultD2.uChainB | 2 => chainResultD4.uChainB

private theorem basisDiv0Q7_decompA (k : Fin 3) :
    659 • (basisDiv0Q7 k).1 = tinyDiv (basisTinyAList k) + Stage2.divFuncRaw (basisUnitA k) := by
  have h1 : Stage2.P1_pt ℚ_[7] = Stage2.mkPt ((0 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) ptD1_ne ptD1_qfPoly := by
    rw [Stage2.P1_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩
  have h2 : Stage2.P2_pt ℚ_[7] = Stage2.mkPt ((1 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) ptD2_ne ptD2_qfPoly := by
    rw [Stage2.P2_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩
  have h4 : Stage2.P4_pt ℚ_[7] = Stage2.mkPt ((1 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ptD4_ne ptD4_qfPoly := by
    rw [Stage2.P4_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩
  fin_cases k
  · simpa [basisDiv0Q7, basisPtQ7, basisTinyAList, basisUnitA, ChainReadoutResult.uChainA, uL10Q7, h1, mul_assoc] using chainResultD1.hdecompA
  · simpa [basisDiv0Q7, basisPtQ7, basisTinyAList, basisUnitA, ChainReadoutResult.uChainA, uL10Q7, h2, mul_assoc] using chainResultD2.hdecompA
  · simpa [basisDiv0Q7, basisPtQ7, basisTinyAList, basisUnitA, ChainReadoutResult.uChainA, uL10Q7, h4, mul_assoc] using chainResultD4.hdecompA

private theorem basisDiv0Q7_decompB (k : Fin 3) :
    659 • (basisDiv0Q7 k).1 = tinyDiv (basisTinyBList k) + Stage2.divFuncRaw (basisUnitB k) := by
  have h1 : Stage2.P1_pt ℚ_[7] = Stage2.mkPt ((0 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) ptD1_ne ptD1_qfPoly := by
    rw [Stage2.P1_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩
  have h2 : Stage2.P2_pt ℚ_[7] = Stage2.mkPt ((1 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) ptD2_ne ptD2_qfPoly := by
    rw [Stage2.P2_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩
  have h4 : Stage2.P4_pt ℚ_[7] = Stage2.mkPt ((1 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ptD4_ne ptD4_qfPoly := by
    rw [Stage2.P4_pt, Stage2.mkPt_eq_iff]; exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num⟩
  fin_cases k
  · simpa [basisDiv0Q7, basisPtQ7, basisTinyBList, basisUnitB, ChainReadoutResult.uChainB, uL10Q7, h1, mul_assoc] using chainResultD1.hdecompB
  · simpa [basisDiv0Q7, basisPtQ7, basisTinyBList, basisUnitB, ChainReadoutResult.uChainB, uL10Q7, h2, mul_assoc] using chainResultD2.hdecompB
  · simpa [basisDiv0Q7, basisPtQ7, basisTinyBList, basisUnitB, ChainReadoutResult.uChainB, uL10Q7, h4, mul_assoc] using chainResultD4.hdecompB

/-- Core global differential exactness: for ANY decomposition `659 • D_k = tinyDiv L + divFuncRaw f`,
`dlogRatio f + ∑_{t ∈ L} rRaw t - 659 * nuFunc k` is a holomorphic 1-form `∑ i, c i * ω_i`. -/
private theorem basis_diff_holo (k : Fin 3)
    (L : List (Disk11 × ℤ_[7] × ℤ_[7])) (f : (Stage2.QfFuncField ℚ_[7])ˣ)
    (hf : 659 • (basisDiv0Q7 k).1 = tinyDiv L + Stage2.divFuncRaw f) :
    ∃ cQ : Fin 3 → ℚ_[7],
      dlogRatio f.val + (∑ j : Fin L.length, rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2) -
        (659 : ℚ_[7]) • nuFunc k =
        ∑ i : Fin 3, algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (cQ i) * omegaRatioFunc i := by
  let Δ : Stage2.QfFuncField ℚ_[7] :=
    dlogRatio f.val + (∑ j : Fin L.length, rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2) -
      algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) 659 * nuFunc k
  let tinyTerm : Fin L.length → Stage2.Div ℚ_[7] := fun j =>
    Finsupp.single (Stage2.ptPlace (diskParamPt (L.get j).1 (L.get j).2.1)) (1 : ℤ) -
    Finsupp.single (Stage2.ptPlace (diskParamPt (L.get j).1 (L.get j).2.2)) 1
  have hΔ_disk : ∀ (D : Disk11) (m : ℤ_[7]), ∃ h : PowerSeries ℚ_[7],
      ptLaurentEmb D m Δ *
        HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec D).omegaPullPS 2))) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] h := by
    intro D m
    let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp ((PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])).comp (shiftPS m))
    let invT : LaurentSeries ℚ_[7] := (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.X : PowerSeries ℚ_[7]))⁻¹
    obtain ⟨h_f, hh_f⟩ := ptLaurentEmb_dlogRatio_sub_ord_invT f D m
    have hr_each : ∀ j : Fin L.length, ∃ h : PowerSeries ℚ_[7],
        ptLaurentEmb D m (rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2) * ψ ((diskSpec D).omegaPullPS 2) -
        HahnSeries.C (Γ := ℤ) ((tinyTerm j (Stage2.ptPlace (diskParamPt D m)) : ℤ) : ℚ_[7]) * invT =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] h := fun j => by
      let t := L.get j
      by_cases hD : t.1 = D
      · obtain ⟨h0, hh0⟩ := ptLaurentEmb_rRaw_mul_omega2_own D t.2.1 t.2.2 m
        have hlin_inv : ∀ n : ℤ_[7], ∃ u : PowerSeries ℚ_[7],
            (HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - n)))))⁻¹ -
            HahnSeries.C (Γ := ℤ) (((Finsupp.single (Stage2.ptPlace (diskParamPt D n)) (1 : ℤ) : Stage2.Div ℚ_[7])
              (Stage2.ptPlace (diskParamPt D m)) : ℤ) : ℚ_[7]) * invT =
            HahnSeries.ofPowerSeries ℤ ℚ_[7] u := fun n => by
          by_cases hmn : m = n
          · subst hmn; refine ⟨0, ?_⟩; simp [invT, Finsupp.single_eq_same]
          · have hne_pt : Stage2.ptPlace (diskParamPt D n) ≠ Stage2.ptPlace (diskParamPt D m) :=
              fun heq => hmn (ptPlace_diskParamPt_inj heq).2.symm
            rw [Finsupp.single_eq_of_ne hne_pt.symm]
            have hc0 : ((7 * (m - n) : ℤ_[7]) : ℚ_[7]) ≠ 0 := fun h0 => by
              have hz := PadicInt.coe_eq_zero.mp h0
              have h7 : (7 : ℤ_[7]) ≠ 0 := fun h => by have := congrArg (algebraMap ℤ_[7] ℚ_[7]) h; norm_num at this
              exact hmn (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h7))
            let p : PowerSeries ℚ_[7] := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - n)))
            have hp0 : PowerSeries.constantCoeff p ≠ 0 := by
              rw [← PowerSeries.coeff_zero_eq_constantCoeff]
              simp only [p, PowerSeries.coeff_map, map_add, PowerSeries.coeff_X, PowerSeries.coeff_C,
                ite_eq_right (fun h => absurd h (by decide : (0 : ℕ) ≠ 1)), map_zero, zero_add]
              exact hc0
            have hpu : IsUnit p := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hp0)
            refine ⟨hpu.unit⁻¹.1, ?_⟩
            have hL : HahnSeries.ofPowerSeries ℤ ℚ_[7] p * HahnSeries.ofPowerSeries ℤ ℚ_[7] hpu.unit⁻¹.1 = 1 := by
              rw [← map_mul, hpu.mul_val_inv, map_one]
            simp only [Int.cast_zero, map_zero, zero_mul, sub_zero]
            exact (eq_inv_of_mul_eq_one_right hL).symm
        obtain ⟨u1, hu1⟩ := hlin_inv t.2.1; obtain ⟨u2, hu2⟩ := hlin_inv t.2.2
        refine ⟨h0 + u1 - u2, ?_⟩
        have htm : tinyTerm j (Stage2.ptPlace (diskParamPt D m)) =
            (Finsupp.single (Stage2.ptPlace (diskParamPt D t.2.1)) (1 : ℤ) : Stage2.Div ℚ_[7]) (Stage2.ptPlace (diskParamPt D m)) -
            (Finsupp.single (Stage2.ptPlace (diskParamPt D t.2.2)) (1 : ℤ) : Stage2.Div ℚ_[7]) (Stage2.ptPlace (diskParamPt D m)) := by
          dsimp only [tinyTerm]; rw [Finsupp.sub_apply, show (L.get j).1 = D from hD]
        rw [htm, show (L.get j).1 = D from hD, map_sub, map_add, ← hu1, ← hu2, ← hh0]
        change ptLaurentEmb D m (rRaw D t.2.1 t.2.2) *
            HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec D).omegaPullPS 2))) - _ = _
        simp only [Int.cast_sub, map_sub, sub_mul]; ring
      · have hne_1 : Stage2.ptPlace (diskParamPt (L.get j).1 (L.get j).2.1) ≠ Stage2.ptPlace (diskParamPt D m) :=
          fun heq => hD (ptPlace_diskParamPt_inj heq).1
        have hne_2 : Stage2.ptPlace (diskParamPt (L.get j).1 (L.get j).2.2) ≠ Stage2.ptPlace (diskParamPt D m) :=
          fun heq => hD (ptPlace_diskParamPt_inj heq).1
        refine ⟨PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
          (shiftPS m (rawThirdKindPullPS t.1 t.2.1 t.2.2 D (Ne.symm hD))), ?_⟩
        have ht0 : tinyTerm j (Stage2.ptPlace (diskParamPt D m)) = 0 := by
          simp only [tinyTerm, Finsupp.sub_apply, Finsupp.single_eq_of_ne hne_1.symm,
            Finsupp.single_eq_of_ne hne_2.symm, sub_self]
        rw [ht0]; simp only [Int.cast_zero, map_zero, zero_mul, sub_zero]
        exact ptLaurentEmb_rRaw_mul_omega2_disj t.1 t.2.1 t.2.2 D (Ne.symm hD) m
    have hnu_loc : ∃ h : PowerSeries ℚ_[7],
        ptLaurentEmb D m (nuFunc k) * ψ ((diskSpec D).omegaPullPS 2) -
        HahnSeries.C (Γ := ℤ) (((basisDiv0Q7 k).1 (Stage2.ptPlace (diskParamPt D m)) : ℤ) : ℚ_[7]) * invT =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] h := by
      by_cases hP0 : D = .P0 ∧ m = 0
      · rcases hP0 with ⟨rfl, rfl⟩
        obtain ⟨h0, hh0⟩ := ptLaurentEmb_nuFunc_P0_res k
        have hval : (basisDiv0Q7 k).1 (Stage2.ptPlace (diskParamPt .P0 0)) = -1 := by
          have hpl : Stage2.ptPlace (diskParamPt .P0 0) = Stage2.Place.inf .P0 := ptPlace_diskParamPt_inf .P0
          have hne : Stage2.ptPlace (basisPtQ7 k) ≠ Stage2.Place.inf .P0 := by
            rw [basisPtQ7_eq_diskParamPt, ← ptPlace_diskParamPt_inf .P0]
            intro heq; have h1 := (ptPlace_diskParamPt_inj heq).1; fin_cases k <;> cases h1
          simp only [basisDiv0Q7, hpl, Finsupp.sub_apply, Finsupp.single_eq_of_ne hne.symm,
            Finsupp.single_eq_same, zero_sub]
        refine ⟨h0, ?_⟩
        rw [hval]; simp only [Int.cast_neg, Int.cast_one, map_neg, map_one, neg_one_mul, sub_neg_eq_add]
        simpa [ψ, shiftPS_zero, invT] using hh0
      · by_cases hBk : D = basisDisk k ∧ m = 0
        · rcases hBk with ⟨rfl, rfl⟩
          obtain ⟨h0, hh0⟩ := ptLaurentEmb_nuFunc_basisDisk_res k
          have hval : (basisDiv0Q7 k).1 (Stage2.ptPlace (diskParamPt (basisDisk k) 0)) = 1 := by
            have hne : Stage2.Place.inf .P0 ≠ Stage2.ptPlace (diskParamPt (basisDisk k) 0) := by
              rw [← ptPlace_diskParamPt_inf .P0]
              intro heq; have h1 := (ptPlace_diskParamPt_inj heq).1; fin_cases k <;> cases h1
            simp only [basisDiv0Q7, basisPtQ7_eq_diskParamPt, Finsupp.sub_apply,
              Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, sub_zero]
          refine ⟨h0, ?_⟩
          rw [hval]; simp only [Int.cast_one, map_one, one_mul]
          simpa [ψ, shiftPS_zero, invT] using hh0
        · have hval0 : (basisDiv0Q7 k).1 (Stage2.ptPlace (diskParamPt D m)) = 0 := by
            have hne1 : Stage2.ptPlace (basisPtQ7 k) ≠ Stage2.ptPlace (diskParamPt D m) := by
              rw [basisPtQ7_eq_diskParamPt]; intro heq
              have h1 := ptPlace_diskParamPt_inj heq; exact hBk ⟨h1.1.symm, h1.2.symm⟩
            have hne2 : Stage2.Place.inf .P0 ≠ Stage2.ptPlace (diskParamPt D m) := by
              rw [← ptPlace_diskParamPt_inf .P0]; intro heq
              have h1 := ptPlace_diskParamPt_inj heq; exact hP0 ⟨h1.1.symm, h1.2.symm⟩
            simp only [basisDiv0Q7, Finsupp.sub_apply, Finsupp.single_eq_of_ne hne1.symm,
              Finsupp.single_eq_of_ne hne2.symm, sub_self]
          rw [hval0]; simp only [Int.cast_zero, map_zero, zero_mul, sub_zero]
          exact ptLaurentEmb_nuFunc_holo_of_ne_poles k D m hP0 hBk
    obtain ⟨h_nu, hh_nu⟩ := hnu_loc
    let h_r : Fin L.length → PowerSeries ℚ_[7] := fun j => Classical.choose (hr_each j)
    refine ⟨h_f + (∑ j : Fin L.length, h_r j) - PowerSeries.C (659 : ℚ_[7]) * h_nu, ?_⟩
    have hsum_app : ∀ (s : Finset (Fin L.length)) (F : Fin L.length → Stage2.Div ℚ_[7]) (u : Stage2.Place ℚ_[7]),
        (∑ x ∈ s, F x) u = ∑ x ∈ s, F x u := fun s F u => by
      induction s using Finset.cons_induction with | empty => simp | cons x s hx ihs => simp
    have hres0 : Stage2.ordAt (Stage2.ptPlace (diskParamPt D m)) f +
        (∑ j : Fin L.length, tinyTerm j (Stage2.ptPlace (diskParamPt D m))) -
        659 * (basisDiv0Q7 k).1 (Stage2.ptPlace (diskParamPt D m)) = 0 := by
      have h1 := congrFun (congrArg DFunLike.coe hf) (Stage2.ptPlace (diskParamPt D m))
      rw [tinyDiv_eq_fin_sum] at h1
      simp only [Finsupp.smul_apply, Finsupp.add_apply, Stage2.divFuncRaw_apply, nsmul_eq_mul, hsum_app] at h1
      change 659 * (basisDiv0Q7 k).1 _ = (∑ j : Fin L.length, tinyTerm j _) + Stage2.ordAt _ f at h1; omega
    have hresQ : ((Stage2.ordAt (Stage2.ptPlace (diskParamPt D m)) f : ℤ) : ℚ_[7]) +
        (∑ j : Fin L.length, ((tinyTerm j (Stage2.ptPlace (diskParamPt D m)) : ℤ) : ℚ_[7])) -
        659 * (((basisDiv0Q7 k).1 (Stage2.ptPlace (diskParamPt D m)) : ℤ) : ℚ_[7]) = 0 := by
      have h := congrArg (Int.cast : ℤ → ℚ_[7]) hres0
      simpa only [Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Int.cast_zero] using h
    have hr_sum : (∑ j : Fin L.length, ptLaurentEmb D m (rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2) * ψ ((diskSpec D).omegaPullPS 2)) -
        HahnSeries.C (Γ := ℤ) (∑ j : Fin L.length, ((tinyTerm j (Stage2.ptPlace (diskParamPt D m)) : ℤ) : ℚ_[7])) * invT =
        HahnSeries.ofPowerSeries ℤ ℚ_[7] (∑ j : Fin L.length, h_r j) := by
      rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => Classical.choose_spec (hr_each j)
    dsimp only [Δ]
    rw [map_sub, map_add, map_sum, map_mul, ptLaurentEmb_algebraMap_Q7, sub_mul, add_mul, Finset.sum_mul,
      map_sub, map_add, map_mul, ofPS_C]
    have hkill : (HahnSeries.C (Γ := ℤ) ((Stage2.ordAt (Stage2.ptPlace (diskParamPt D m)) f : ℤ) : ℚ_[7]) +
        HahnSeries.C (Γ := ℤ) (∑ j : Fin L.length, ((tinyTerm j (Stage2.ptPlace (diskParamPt D m)) : ℤ) : ℚ_[7])) -
        HahnSeries.C (Γ := ℤ) (659 : ℚ_[7]) *
          HahnSeries.C (Γ := ℤ) (((basisDiv0Q7 k).1 (Stage2.ptPlace (diskParamPt D m)) : ℤ) : ℚ_[7])) * invT = 0 := by
      rw [← map_mul, ← map_add, ← map_sub, hresQ, map_zero, zero_mul]
    linear_combination hh_f + hr_sum - HahnSeries.C (659 : ℚ_[7]) * hh_nu + hkill
  have hΔ_rr : Δ ∈ Stage2.rrSpace (1 • Stage2.H_Z ℚ_[7]) := by
    intro hΔ0 v
    cases v with
    | inr p =>
      change -(1 • Stage2.H_Z ℚ_[7]) (Stage2.Place.inf p) ≤ Stage2.ordAt (Stage2.Place.inf p) (Units.mk0 Δ hΔ0)
      conv_rhs => rw [← ptPlace_diskParamPt_inf p, ordAt_ptPlace_eq_ptLaurentEmb_order (infPlaceToDisk p) 0 (Units.mk0 Δ hΔ0)]
      simp only [Units.val_mk0]
      obtain ⟨h, hh⟩ := hΔ_disk (infPlaceToDisk p) 0
      have hω2_ord : (HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).omegaPullPS 2)))).order =
          Stage2.H_Z ℚ_[7] (Stage2.Place.inf p) := by
        rw [shiftPS_zero]
        let D := infPlaceToDisk p; let S := diskSpec D
        have hs_ne : (S.sign : ℚ_[7]) ≠ 0 := by dsimp [DiskSpec.sign]; cases S.chart <;> norm_num
        have hi_ne : ((PowerSeries.coeff 0 S.invDQPS : ℤ_[7]) : ℚ_[7]) ≠ 0 := by
          intro h0; have hz := PadicInt.coe_eq_zero.mp h0
          have hm := congrArg (PowerSeries.coeff 0) S.invDQPS_mul
          rw [coeff0_mul_ps, hz, zero_mul, PowerSeries.coeff_one] at hm; simp at hm
        have hu_ord : (HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.C S.sign * S.invDQPS))).order = 0 := by
          have hc0 : PowerSeries.coeff 0 (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.C S.sign * S.invDQPS)) ≠ 0 := by
            rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul]; exact mul_ne_zero hs_ne hi_ne
          exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [ofPS_coeff_zero]; exact hc0)) (ofPS_order_nonneg _)
        have hu_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.C S.sign * S.invDQPS)) ≠ 0 := by
          intro h0; have hc := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0
          rw [ofPS_coeff_zero, HahnSeries.coeff_zero, PowerSeries.coeff_map, PowerSeries.coeff_C_mul] at hc
          exact (mul_ne_zero hs_ne hi_ne) hc
        have hω_split : S.omegaPullPS 2 = (PowerSeries.C S.sign * S.invDQPS) * S.zPS := by dsimp [DiskSpec.omegaPullPS]; ring
        have hz_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.zPS) ≠ 0 := by
          simpa [shiftPS_zero] using disk_zPS_shift_Q7_ne_zero D 0
        rw [hω_split, map_mul, map_mul, HahnSeries.order_mul hu_ne hz_ne, hu_ord, zero_add]
        have hz_ord_eq : ∀ (n : ℕ),
            (∀ j < n, PowerSeries.coeff j S.zPS = 0) → PowerSeries.coeff n S.zPS ≠ 0 →
            (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.zPS)).order = (n : ℤ) := by
          intro n hlt hne_n
          have hcn : (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.zPS)).coeff (n : ℤ) ≠ 0 := by
            rw [ofPS_coeff_nat, PowerSeries.coeff_map]; exact fun h0 => hne_n (PadicInt.coe_inj.mp h0)
          apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hcn)
          by_contra hlt_ord; push Not at hlt_ord
          have hne_ord := HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hz_ne).symm
          cases ho : (HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) S.zPS)).order with
          | ofNat r =>
            rw [ho, Int.ofNat_eq_natCast] at hlt_ord hne_ord
            rw [ofPS_coeff_nat, PowerSeries.coeff_map, hlt r (by omega), map_zero] at hne_ord; exact hne_ord rfl
          | negSucc r => rw [ho] at hne_ord; exact hne_ord (ofPS_coeff_neg _ (by omega))
        cases p with
        | P0 =>
          rw [Stage2.H_Z_apply_P0]
          rcases coeff_P0_zPS with ⟨hc0, hc1, hc2⟩
          refine hz_ord_eq 2 ?_ (by change PowerSeries.coeff 2 (diskSpec .P0).zPS ≠ 0; rw [hc2]; exact one_ne_zero)
          intro j hj; change PowerSeries.coeff j (diskSpec .P0).zPS = 0
          have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl <;> assumption
        | P1 =>
          rw [Stage2.H_Z_apply_P1]
          have hzX : S.zPS = PowerSeries.X := by simp [S, D, infPlaceToDisk, diskSpec, DiskSpec.zPS, DiskSpec.coordsFromW]
          refine hz_ord_eq 1 ?_ (by simp [hzX])
          intro j hj; rcases Nat.lt_one_iff.mp hj with rfl; simp [hzX]
        | P2 =>
          rw [Stage2.H_Z_apply_P2]
          have hc0 : PowerSeries.coeff 0 S.zPS = 0 := by
            change PowerSeries.coeff 0 (diskSpec .P2).zPS = 0
            rw [(diskSpec .P2).coeff0_coords.2.2]; simp [diskSpec]
          have hc1 : PowerSeries.coeff 1 S.zPS ≠ 0 := by
            change PowerSeries.coeff 1 (diskSpec .P2).zPS ≠ 0
            have h1 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 (diskSpec .P2).zPS) = (diskZ5 .P2).c1 :=
              congrArg ModSer5.c1 (toModSer5_coords .P2).2.2
            intro h0; rw [h0, map_zero] at h1; revert h1; decide
          refine hz_ord_eq 1 ?_ hc1
          intro j hj; rcases Nat.lt_one_iff.mp hj with rfl; exact hc0
      have hΔL_ne : ptLaurentEmb (infPlaceToDisk p) 0 Δ ≠ 0 :=
        fun h0 => hΔ0 ((ptLaurentEmb (infPlaceToDisk p) 0).injective (h0.trans (map_zero _).symm))
      have hωL_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS 0 ((diskSpec (infPlaceToDisk p)).omegaPullPS 2))) ≠ 0 := by
        intro h0; have ho := congrArg HahnSeries.order h0; rw [hω2_ord, HahnSeries.order_zero] at ho
        cases p <;> simp [Stage2.H_Z_apply_P0, Stage2.H_Z_apply_P1, Stage2.H_Z_apply_P2] at ho
      have hmul_ord := congrArg HahnSeries.order hh
      rw [HahnSeries.order_mul hΔL_ne hωL_ne, hω2_ord] at hmul_ord
      have hnn : 0 ≤ (HahnSeries.ofPowerSeries ℤ ℚ_[7] h).order := ofPS_order_nonneg h
      simp only [one_smul]; omega
    | inl w =>
      change -(1 • Stage2.H_Z ℚ_[7]) (Stage2.Place.fin w) ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 Δ hΔ0)
      simp only [one_smul, Stage2.H_Z_apply_fin, neg_zero]
      by_cases hhit : Stage2.Place.fin w = Stage2.ptPlace (basisPtQ7 k) ∨
          ∃ j : Fin L.length, Stage2.Place.fin w = Stage2.ptPlace (diskParamPt (L.get j).1 (L.get j).2.1) ∨
            Stage2.Place.fin w = Stage2.ptPlace (diskParamPt (L.get j).1 (L.get j).2.2)
      · have hex_Dm : ∃ D m, Stage2.Place.fin w = Stage2.ptPlace (diskParamPt D m) := by
          rcases hhit with h1 | ⟨j, h1 | h1⟩
          · exact ⟨basisDisk k, 0, by rwa [← basisPtQ7_eq_diskParamPt]⟩
          · exact ⟨(L.get j).1, (L.get j).2.1, h1⟩
          · exact ⟨(L.get j).1, (L.get j).2.2, h1⟩
        rcases hex_Dm with ⟨D, m, hpl⟩
        have hz_ne : evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec D).zPS ≠ 0 := by
          intro hz0; rcases (evalPS_zPS_eq_zero_iff D m).mp hz0 with ⟨p, hQ, hm⟩
          rw [hQ, hm, ptPlace_diskParamPt_inf] at hpl; cases hpl
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hω0, _, _⟩ := disk_aff_ps_spec D m hz_ne
        obtain ⟨h, hh⟩ := hΔ_disk D m
        have hΔL_ne : ptLaurentEmb D m Δ ≠ 0 :=
          fun h0 => hΔ0 ((ptLaurentEmb D m).injective (h0.trans (map_zero _).symm))
        have hωL_ne : HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec D).omegaPullPS 2))) ≠ 0 :=
          fun h0 => hω0 (by have := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0; simpa [ofPS_coeff_zero] using this)
        have hω_ord : (HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ((diskSpec D).omegaPullPS 2)))).order = 0 :=
          le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [ofPS_coeff_zero]; exact hω0)) (ofPS_order_nonneg _)
        rw [hpl, ordAt_ptPlace_eq_ptLaurentEmb_order D m (Units.mk0 Δ hΔ0)]
        simp only [Units.val_mk0]
        have hmul_ord := congrArg HahnSeries.order hh
        rw [HahnSeries.order_mul hΔL_ne hωL_ne, hω_ord, add_zero] at hmul_ord
        rw [hmul_ord]; exact ofPS_order_nonneg h
      · push Not at hhit
        have hord_f : Stage2.ordAt (Stage2.Place.fin w) f = 0 := by
          have h1 := congrFun (congrArg DFunLike.coe hf) (Stage2.Place.fin w)
          rw [tinyDiv_eq_fin_sum] at h1
          have hsum_app : ∀ (s : Finset (Fin L.length)) (F : Fin L.length → Stage2.Div ℚ_[7]) (u : Stage2.Place ℚ_[7]),
              (∑ x ∈ s, F x) u = ∑ x ∈ s, F x u := fun s F u => by
            induction s using Finset.cons_induction with | empty => simp | cons x s hx ihs => simp
          have hneP0 : Stage2.Place.fin w ≠ Stage2.Place.inf .P0 := by intro h; cases h
          have hb0 : (basisDiv0Q7 k).1 (Stage2.Place.fin w) = 0 := by
            simp only [basisDiv0Q7, Finsupp.sub_apply, Finsupp.single_eq_of_ne hhit.1,
              Finsupp.single_eq_of_ne hneP0, sub_self]
          have ht0 : (∑ j : Fin L.length, tinyTerm j (Stage2.Place.fin w)) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              simp only [tinyTerm, Finsupp.sub_apply, Finsupp.single_eq_of_ne (hhit.2 j).1,
                Finsupp.single_eq_of_ne (hhit.2 j).2, sub_self]
          simp only [Finsupp.smul_apply, Finsupp.add_apply, Stage2.divFuncRaw_apply, nsmul_eq_mul, hsum_app,
            hb0, mul_zero] at h1
          change 0 = (∑ j : Fin L.length, tinyTerm j (Stage2.Place.fin w)) + Stage2.ordAt (Stage2.Place.fin w) f at h1
          rw [ht0, zero_add] at h1; exact h1.symm
        have hord_add : ∀ a b : Stage2.QfFuncField ℚ_[7],
            (∀ ha : a ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 a ha)) →
            (∀ hb : b ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 b hb)) →
            ∀ hab : a + b ≠ 0, 0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (a + b) hab) := by
          intro a b ha hb hab
          by_cases ha0 : a = 0
          · subst ha0; simp only [zero_add] at hab ⊢; exact hb hab
          · by_cases hb0 : b = 0
            · subst hb0; simp only [add_zero] at hab ⊢; exact ha hab
            · exact le_trans (le_min (ha ha0) (hb hb0)) (Stage2.ordAt_add_ge _ ha0 hb0 hab)
        have hord_sum : ∀ s : Finset (Fin L.length),
            ∀ hs : ∑ j ∈ s, rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2 ≠ 0,
              0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 (∑ j ∈ s, rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2) hs) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro hs; simp at hs
          | insert x s hx ih =>
            intro hs
            have hsum_eq : ∑ j ∈ insert x s, rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2 =
                rRaw (L.get x).1 (L.get x).2.1 (L.get x).2.2 + ∑ j ∈ s, rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2 :=
              Finset.sum_insert hx
            have hs' : rRaw (L.get x).1 (L.get x).2.1 (L.get x).2.2 +
                ∑ j ∈ s, rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2 ≠ 0 := hsum_eq ▸ hs
            rw [show Units.mk0 _ hs = Units.mk0 _ hs' from by ext; exact hsum_eq]
            exact hord_add _ _ (ordAt_rRaw_nonneg_of_ne_poles _ _ _ w (hhit.2 x).1 (hhit.2 x).2) ih hs'
        have hord_nu : ∀ hn : -(algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) 659 * nuFunc k) ≠ 0,
            0 ≤ Stage2.ordAt (Stage2.Place.fin w) (Units.mk0 _ hn) := by
          intro hn
          have hnu0 : nuFunc k ≠ 0 := fun h => hn (by simp [h])
          have h659 : (659 : ℚ_[7]) ≠ 0 := by norm_num
          have hu : Units.mk0 (-(algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) 659 * nuFunc k)) hn =
              -(Units.mk0 (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) 659)
                  (fun h => h659 ((algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7])).injective (h.trans (map_zero _).symm))) *
                Units.mk0 (nuFunc k) hnu0) := by ext; rfl
          rw [hu, Stage2.ordAt_neg, Stage2.ordAt_mul, Stage2.ordAt_const _ h659, zero_add]
          exact ordAt_nuFunc_fin_nonneg k w (fun hk => by subst hk; exact hhit.1) hnu0
        have hΔ_eq : Δ = (dlogRatio f.val + ∑ j : Fin L.length, rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2) +
            -(algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) 659 * nuFunc k) := sub_eq_add_neg _ _
        have hΔ0' : (dlogRatio f.val + ∑ j : Fin L.length, rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2) +
            -(algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) 659 * nuFunc k) ≠ 0 := hΔ_eq ▸ hΔ0
        rw [show Units.mk0 Δ hΔ0 = Units.mk0 _ hΔ0' from by ext; exact hΔ_eq]
        exact hord_add _ _ (hord_add _ _ (ordAt_dlogRatio_nonneg_of_ord_zero w f hord_f) (hord_sum Finset.univ)) hord_nu hΔ0'
  obtain ⟨v1, hv1⟩ := Stage2.toFuncField_surj_rrSpace 1 hΔ_rr
  let mx : Stage2.ReducedMon 1 := ⟨(1, 0, 0), by decide, by decide⟩
  let my : Stage2.ReducedMon 1 := ⟨(0, 1, 0), by decide, by decide⟩
  let mz : Stage2.ReducedMon 1 := ⟨(0, 0, 1), by decide, by decide⟩
  refine ⟨![v1 mx, v1 my, v1 mz], ?_⟩
  have hfin : (Finset.univ : Finset (Stage2.ReducedMon 1)) = {mx, my, mz} := by
    ext ⟨⟨a, b, c⟩, hd, _⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    dsimp only at hd
    have hcases : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hsc : ∀ q : ℚ_[7], Stage2.affToFuncField ℚ_[7] (algebraMap ℚ_[7] (Stage2.QfAffRing ℚ_[7]) q) =
      algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) q := fun q =>
    (IsScalarTower.algebraMap_apply ℚ_[7] (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) q).symm
  rw [Algebra.smul_def]; change Δ = _
  rw [← hv1, Fin.sum_univ_three]
  change Stage2.affToFuncField ℚ_[7] (Stage2.toAffFunc 1 v1) = _
  rw [Stage2.toAffFunc_apply, hfin,
    Finset.sum_insert (by simp [show mx ≠ my by decide, show mx ≠ mz by decide]),
    Finset.sum_insert (by simp [show my ≠ mz by decide]), Finset.sum_singleton]
  simp only [mx, my, mz, omegaRatioFunc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, pow_one, pow_zero, mul_one, one_mul, map_add, map_mul,
    Algebra.smul_def, hsc]
  rw [show Stage2.affToFuncField ℚ_[7] = algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) from rfl]; ring

private lemma exists_Z7_of_mulVec_Z7 (M : Matrix (Fin 3) (Fin 3) ℤ_[7])
    (hdet : PadicInt.toZMod M.det ≠ 0) (cQ : Fin 3 → ℚ_[7])
    (hZ : ∀ r : Fin 3, ∃ z : ℤ_[7], (∑ i : Fin 3, cQ i * (M r i : ℚ_[7])) = (z : ℚ_[7])) :
    ∃ cZ : Fin 3 → ℤ_[7], ∀ i : Fin 3, cQ i = (cZ i : ℚ_[7]) := by
  let invM : Matrix (Fin 3) (Fin 3) ℤ_[7] := invOfToZModNeZero M.det hdet • M.adjugate
  have hinvM : invM * M = 1 := by
    dsimp only [invM]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, invOfToZModNeZero_mul, one_smul]
  let z : Fin 3 → ℤ_[7] := fun r => Classical.choose (hZ r)
  have hz : ∀ r : Fin 3, ∑ i : Fin 3, (M r i : ℚ_[7]) * cQ i = (z r : ℚ_[7]) := fun r => by
    have h := Classical.choose_spec (hZ r)
    simpa only [z, mul_comm] using h
  refine ⟨invM *ᵥ z, fun i => ?_⟩
  have h1 : (M.map (algebraMap ℤ_[7] ℚ_[7]) *ᵥ cQ) = fun r => (z r : ℚ_[7]) := by
    ext r; simpa [Matrix.mulVec, dotProduct] using hz r
  have h2 := congrFun (congrArg ((invM.map (algebraMap ℤ_[7] ℚ_[7])).mulVec) h1) i
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hinvM, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec] at h2
  rw [h2]; simp [Matrix.mulVec, dotProduct, PadicInt.coe_sum, PadicInt.coe_mul]

private lemma pairTinySingle_eq_fin_sum' (L : List (Disk11 × ℤ_[7] × ℤ_[7])) (Q : Disk11)
    (hne : ∀ t ∈ L, Q ≠ t.1) (n₁ n₀ : ℤ_[7]) :
    pairTinySingle L Q hne n₁ n₀ =
      ∑ j : Fin L.length, pairThirdKindAll (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q
        (hne (L.get j) (List.get_mem L j)) n₁ n₀ := by
  induction L with
  | nil => simp [pairTinySingle]
  | cons t rest ih =>
    rw [pairTinySingle, ih (fun s hs => hne s (List.mem_cons_of_mem t hs))]
    change _ = ∑ j : Fin (rest.length + 1), _
    rw [Fin.sum_univ_succ]; rfl

private theorem exists_alpha_of_decomp (k : Fin 3)
    (L : List (Disk11 × ℤ_[7] × ℤ_[7])) (f : (Stage2.QfFuncField ℚ_[7])ˣ)
    (hf : 659 • (basisDiv0Q7 k).1 = tinyDiv L + Stage2.divFuncRaw f)
    (hL_quad : (∀ t ∈ L, t.1 ∈ quadA.toFinset) ∨ (∀ t ∈ L, t.1 ∈ quadB.toFinset))
    (Q3 : Fin 3 → Disk11)
    (hQ3_valid : ∀ r : Fin 3, Q3 r ≠ .P0 ∧ Q3 r ≠ basisDisk k ∧ ∀ t ∈ L, t.1 ≠ Q3 r)
    (hQ3_det : PadicInt.toZMod (Matrix.of fun r i : Fin 3 => PowerSeries.coeff 0 ((diskSpec (Q3 r)).omegaPullPS i)).det ≠ 0) :
    ∃ α : Fin 3 → ℤ_[7],
      ∀ (Q : Disk11) (hQ : Q ≠ .P0 ∧ Q ≠ basisDisk k), (∀ t ∈ L, t.1 ≠ Q) → ∀ (m : ℤ_[7]),
        h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ (basisDiv0Q7 k) =
          intPS (nuPullPS k Q hQ) m + ∑ i : Fin 3, α i * intOmega Q i m := by
  obtain ⟨cQ, hcQ⟩ := basis_diff_holo k L f hf
  let Dp : Stage2.Div ℚ_[7] := 659 • Finsupp.single (Stage2.ptPlace (basisPtQ7 k)) 1 +
    ∑ j : Fin L.length, Finsupp.single (Stage2.ptPlace (diskParamPt (L.get j).1 (L.get j).2.2)) 1
  let Dm : Stage2.Div ℚ_[7] := 659 • Finsupp.single (Stage2.Place.inf .P0) 1 +
    ∑ j : Fin L.length, Finsupp.single (Stage2.ptPlace (diskParamPt (L.get j).1 (L.get j).2.1)) 1
  have hDp_nn : 0 ≤ Dp := add_nonneg (smul_nonneg (by omega) (Finsupp.single_nonneg.mpr (by norm_num)))
    (Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr (by norm_num))
  have hDm_nn : 0 ≤ Dm := add_nonneg (smul_nonneg (by omega) (Finsupp.single_nonneg.mpr (by norm_num)))
    (Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr (by norm_num))
  have hf_sub : Stage2.divFuncRaw f = Dp - Dm := by
    have h1 := eq_sub_of_add_eq' hf.symm
    rw [h1, tinyDiv_eq_fin_sum, basisDiv0Q7]
    ext v; simp only [Dp, Dm, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul]
    have hsum_app : ∀ (s : Finset (Fin L.length)) (F : Fin L.length → Stage2.Div ℚ_[7]) (u : Stage2.Place ℚ_[7]),
        (∑ x ∈ s, F x) u = ∑ x ∈ s, F x u := fun s F u => by
      induction s using Finset.cons_induction with | empty => simp | cons x s hx ihs => simp
    rw [hsum_app, hsum_app, hsum_app]; simp only [Finsupp.sub_apply, Finset.sum_sub_distrib]; ring
  have hred_avoid : ∀ (Q : Disk11), Q ≠ .P0 ∧ Q ≠ basisDisk k → (∀ t ∈ L, t.1 ≠ Q) →
      redDiv7 Dp (Stage2.ptPlace (diskPt7 Q)) = 0 ∧ redDiv7 Dm (Stage2.ptPlace (diskPt7 Q)) = 0 := by
    intro Q hQ hQL
    have hsum_app : ∀ (s : Finset (Fin L.length)) (F : Fin L.length → Stage2.Div (ZMod 7)) (u : Stage2.Place (ZMod 7)),
        (∑ x ∈ s, F x) u = ∑ x ∈ s, F x u := fun s F u => by
      induction s using Finset.cons_induction with | empty => simp | cons x s hx ihs => simp
    have hne_P0 : Stage2.ptPlace (diskPt7 .P0) ≠ Stage2.ptPlace (diskPt7 Q) :=
      fun h => hQ.1 (diskPt7_injective (Stage2.ptPlace_injective (ZMod 7) h)).symm
    have hne_Bk : Stage2.ptPlace (diskPt7 (basisDisk k)) ≠ Stage2.ptPlace (diskPt7 Q) :=
      fun h => hQ.2 (diskPt7_injective (Stage2.ptPlace_injective (ZMod 7) h)).symm
    have hne_L : ∀ j : Fin L.length, Stage2.ptPlace (diskPt7 (L.get j).1) ≠ Stage2.ptPlace (diskPt7 Q) := fun j h =>
      hQL (L.get j) (List.get_mem L j) (diskPt7_injective (Stage2.ptPlace_injective (ZMod 7) h))
    constructor
    · simp only [Dp, basisPtQ7_eq_diskParamPt, map_add, map_nsmul, map_sum, redDiv7_ptPlace, redPt7_diskParamPt,
        Finsupp.add_apply, Finsupp.smul_apply, hsum_app, Finsupp.single_eq_of_ne hne_Bk.symm, smul_zero, zero_add]
      exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hne_L j).symm
    · dsimp only [Dm]
      rw [← ptPlace_diskParamPt_inf .P0]
      simp only [infPlaceToDisk, map_add, map_nsmul, map_sum, redDiv7_ptPlace, redPt7_diskParamPt,
        Finsupp.add_apply, Finsupp.smul_apply, hsum_app, Finsupp.single_eq_of_ne hne_P0.symm, smul_zero, zero_add]
      exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hne_L j).symm
  have hpull_Q : ∀ (Q : Disk11) (hQ : Q ≠ .P0 ∧ Q ≠ basisDisk k) (hQL : ∀ t ∈ L, t.1 ≠ Q),
      ∃ (gZ : PowerSeries ℤ_[7]),
        (∀ m : ℤ_[7],
          659 * h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ (basisDiv0Q7 k) =
            intPS gZ m - ∑ i : Fin 3, (∑ j : Fin L.length, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i) * intOmega Q i m) ∧
        PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (gZ - PowerSeries.C 659 * nuPullPS k Q hQ) =
          ∑ i : Fin 3, PowerSeries.C (cQ i) * PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) ((diskSpec Q).omegaPullPS i) := by
    intro Q hQ hQL
    obtain ⟨hQp, hQm⟩ := hred_avoid Q hQ hQL
    obtain ⟨fQ_ps, hfQ_nz, hdlog_Q, hlog_Q⟩ := exists_unit_ps_on_disk f Dp Dm hDp_nn hDm_nn hf_sub Q hQp hQm
    let invFQ := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hfQ_nz)).unit⁻¹.1
    let gZ : PowerSeries ℤ_[7] := derivPS fQ_ps * invFQ +
      ∑ j : Fin L.length, rawThirdKindPullPS (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q (Ne.symm (hQL (L.get j) (List.get_mem L j)))
    refine ⟨gZ, ?_, ?_⟩
    · intro m
      let E : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩
      have hdisj_LE : ∀ t₁ ∈ L, ∀ t₂ ∈ tinyRepN 659 [(Q, m, 0)], t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ => by
        rw [List.mem_singleton.mp (mem_tinyRepN_iff ht₂)]; exact Ne.symm (hQL t₁ ht₁)
      have hDE : Disjoint (basisDiv0Q7 k).1.support E.1.support := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        have h1 : v = Stage2.ptPlace (basisPtQ7 k) ∨ v = Stage2.Place.inf .P0 := by
          by_contra hnot; push Not at hnot; rw [Finsupp.mem_support_iff] at hv1
          apply hv1
          simp only [basisDiv0Q7, Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1,
            Finsupp.single_eq_of_ne hnot.2, sub_self]
        have h2 : v = Stage2.ptPlace (diskParamPt Q m) ∨ v = Stage2.ptPlace (diskParamPt Q 0) := by
          by_contra hnot; push Not at hnot; rw [Finsupp.mem_support_iff] at hv2
          apply hv2
          simp only [E, tinyDiv, add_zero, Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1,
            Finsupp.single_eq_of_ne hnot.2, sub_self]
        rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
        · rw [basisPtQ7_eq_diskParamPt] at heq; exact hQ.2 (ptPlace_diskParamPt_inj heq).1.symm
        · rw [basisPtQ7_eq_diskParamPt] at heq; exact hQ.2 (ptPlace_diskParamPt_inj heq).1.symm
        · rw [← ptPlace_diskParamPt_inf .P0] at heq; exact hQ.1 (ptPlace_diskParamPt_inj heq).1.symm
        · rw [← ptPlace_diskParamPt_inf .P0] at heq; exact hQ.1 (ptPlace_diskParamPt_inj heq).1.symm
      have hL_E : Disjoint (tinyDiv L).support E.1.support :=
        disjoint_tinyDiv_support (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hQL t₁ ht₁))
      have hE659 : 659 • E.1 = tinyDiv (tinyRepN 659 [(Q, m, 0)]) + Stage2.divFuncRaw 1 := by
        rw [Stage2.divFuncRaw_one, add_zero, tinyDiv_tinyRepN]
      have hE659_D : Disjoint (tinyDiv (tinyRepN 659 [(Q, m, 0)])).support (basisDiv0Q7 k).1.support := by
        rw [tinyDiv_tinyRepN]
        exact Disjoint.mono_left (fun v hv => by
          rw [Finsupp.mem_support_iff] at hv ⊢; simp only [Finsupp.smul_apply, nsmul_eq_mul] at hv
          exact fun h0 => hv (by rw [h0, mul_zero])) hDE.symm
      have hloc_eq : h7LocQ7 E (basisDiv0Q7 k) = h7Raw (basisDiv0Q7 k) L (tinyRepN 659 [(Q, m, 0)]) hdisj_LE f 1 := by
        rcases hL_quad with hLA | hLB
        · rw [h7LocQ7_symm E (basisDiv0Q7 k)]
          exact h7LocQ7_eq_h7Raw_of_disj_quadB hDE hdisj_LE
            (fun t ht => Finset.disjoint_left.mp disjoint_quadA_quadB (hLA t ht)) hL_E hE659_D hf hE659
        · have hdisj_EL : ∀ t₁ ∈ tinyRepN 659 [(Q, m, 0)], ∀ t₂ ∈ L, t₂.1 ≠ t₁.1 :=
            fun t₁ ht₁ t₂ ht₂ => (hdisj_LE t₂ ht₂ t₁ ht₁).symm
          rw [h7LocQ7_eq_h7Raw_of_in_quadB hDE.symm hdisj_EL hLB hL_E hE659 hf]
          exact h7Raw_symm hDE.symm hdisj_EL hE659_D hL_E hE659 hf
      rw [hloc_eq]; unfold h7Raw
      have hev1 : Stage2.evalDiv (1 : (Stage2.QfFuncField ℚ_[7])ˣ) (basisDiv0Q7 k).1 = 1 := by
        unfold Stage2.evalDiv; refine Finset.prod_eq_one fun v _ => ?_
        change (Stage2.normRes v 1) ^ ((basisDiv0Q7 k).1 v) = 1; rw [Stage2.normRes_one, one_zpow]
      rw [hev1, log7_one, mul_zero, add_zero,
        pairTinyList_tinyRepN_right 659 L [(Q, m, 0)]
          (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hQL t₁ ht₁)),
        tinyDiv_tinyRepN]
      have hord_fE : ∀ v ∈ E.1.support, Stage2.ordAt v f = 0 := fun v hv => by
        have hdisj_fE : Disjoint (Stage2.divFuncRaw f).support E.1.support := by
          rw [eq_sub_of_add_eq' hf.symm]
          refine Disjoint.mono_left (fun u hu => ?_) (Finset.disjoint_union_left.mpr ⟨hDE, hL_E⟩)
          rw [Finsupp.mem_support_iff] at hu; rw [Finset.mem_union]
          by_contra hnot; push Not at hnot
          exact hu (by simp [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2])
        simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj_fE.symm hv)
      have hsm_log : log7 (Stage2.evalDiv f (659 • E.1)) = (659 : ℤ_[7]) * log7 (Stage2.evalDiv f E.1) := by
        have hsm : (659 : ℕ) • E.1 = (659 : ℤ) • E.1 := (natCast_zsmul E.1 659).symm
        rw [hsm, log7_evalDiv_zsmul (659 : ℤ) hord_fE]; simp
      rw [hsm_log, show ((659 : ℕ) : ℤ_[7]) = (659 : ℤ_[7]) from rfl]
      have hmul : (659 : ℤ_[7]) * inv659Z7 = 1 := mul_inv659Z7
      have hsimp : (659 : ℤ_[7]) * (inv659Z7 ^ 2 *
          ((659 : ℤ_[7]) * pairTinyList L [(Q, m, 0)]
            (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hQL t₁ ht₁)) +
          (659 : ℤ_[7]) * log7 (Stage2.evalDiv f E.1))) =
          pairTinyList L [(Q, m, 0)]
            (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hQL t₁ ht₁)) +
          log7 (Stage2.evalDiv f E.1) := by
        calc _ = ((659 : ℤ_[7]) * inv659Z7) ^ 2 * (pairTinyList L [(Q, m, 0)] _ + log7 (Stage2.evalDiv f E.1)) := by ring
          _ = _ := by rw [hmul, one_pow, one_mul]
      rw [hsimp, hlog_Q m]
      have hpair_eq : pairTinyList L [(Q, m, 0)]
          (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hQL t₁ ht₁)) =
          ∑ j : Fin L.length, pairThirdKindAll (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q
            (Ne.symm (hQL (L.get j) (List.get_mem L j))) m 0 := by
        rw [pairTinyList, pairTinyList, add_zero]; exact pairTinySingle_eq_fin_sum' L Q _ m 0
      have hint_sum : ∀ {α : Type} (s : Finset α) (F : α → PowerSeries ℤ_[7]),
          intPS (∑ a ∈ s, F a) m = ∑ a ∈ s, intPS (F a) m := fun s F => by
        induction s using Finset.induction_on with
        | empty =>
          have hz : ∀ n : ℕ, intPSCoeff 0 n * m ^ n = 0 := fun n => by cases n <;> simp [intPSCoeff, scaleDiv7Pow_zero]
          simp [intPS, hz]
        | insert a s ha ih => rw [Finset.sum_insert ha, intPS_add, ih, Finset.sum_insert ha]
      have hptk : ∀ j : Fin L.length,
          pairThirdKindAll (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q
            (Ne.symm (hQL (L.get j) (List.get_mem L j))) m 0 =
          intPS (rawThirdKindPullPS (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q
            (Ne.symm (hQL (L.get j) (List.get_mem L j)))) m -
          ∑ i : Fin 3, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i * intOmega Q i m := fun j => by
        unfold pairThirdKindAll thirdKindPullPS
        rw [intPS_zero, sub_zero]
        have hsub_int : ∀ a b : PowerSeries ℤ_[7], intPS (a - b) m = intPS a m - intPS b m := fun a b => by
          have h := intPS_add (a - b) b m; rw [sub_add_cancel] at h; linear_combination -h
        rw [hsub_int, hint_sum (Finset.univ : Finset (Fin 3)) (fun i : Fin 3 =>
          PowerSeries.C (hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i) * (diskSpec Q).omegaPullPS i)]
        congr 1; refine Finset.sum_congr rfl fun i _ => by rw [intPS_C_mul]; rfl
      rw [hpair_eq]
      simp_rw [hptk, Finset.sum_sub_distrib]
      dsimp only [gZ]
      rw [intPS_add, hint_sum (Finset.univ : Finset (Fin L.length)) (fun j : Fin L.length =>
        rawThirdKindPullPS (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q (Ne.symm (hQL (L.get j) (List.get_mem L j))))]
      have hsw : ∑ j : Fin L.length, ∑ i : Fin 3, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i * intOmega Q i m =
          ∑ i : Fin 3, (∑ j : Fin L.length, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i) * intOmega Q i m := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      rw [hsw]; ring
    · let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
        (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
      have hEq := congrArg (fun x => ptLaurentEmb Q 0 x * ψ ((diskSpec Q).omegaPullPS 2)) hcQ
      rw [map_sub, map_add, map_sum, sub_mul, add_mul, Finset.sum_mul, map_sum, Finset.sum_mul, hdlog_Q] at hEq
      have h659 : ptLaurentEmb Q 0 ((659 : ℚ_[7]) • nuFunc k) * ψ ((diskSpec Q).omegaPullPS 2) =
          ψ (PowerSeries.C 659 * nuPullPS k Q hQ) := by
        rw [Algebra.smul_def, map_mul, ptLaurentEmb_algebraMap_Q7, mul_assoc,
          ptLaurentEmb_nuFunc_mul_omega2 k Q hQ, map_mul]
        exact congrArg (· * ψ (nuPullPS k Q hQ)) (by
          change HahnSeries.C (659 : ℚ_[7]) =
            HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.C (659 : ℤ_[7])))
          rw [PowerSeries.map_C, ofPS_C, map_ofNat (algebraMap ℤ_[7] ℚ_[7]) 659])
      have hrQ : ∑ j : Fin L.length,
            ptLaurentEmb Q 0 (rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2) * ψ ((diskSpec Q).omegaPullPS 2) =
          ψ (∑ j : Fin L.length, rawThirdKindPullPS (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q
            (Ne.symm (hQL (L.get j) (List.get_mem L j)))) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        have h := ptLaurentEmb_rRaw_mul_omega2_disj (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q
          (Ne.symm (hQL (L.get j) (List.get_mem L j))) 0
        rw [shiftPS_zero, shiftPS_zero] at h; exact h
      have hwQ : ∑ i : Fin 3,
            ptLaurentEmb Q 0 (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (cQ i) * omegaRatioFunc i) *
              ψ ((diskSpec Q).omegaPullPS 2) =
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (∑ i : Fin 3, PowerSeries.C (cQ i) * PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) ((diskSpec Q).omegaPullPS i)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, ptLaurentEmb_algebraMap_Q7, mul_assoc]
        have hω := ptLaurentEmb_omegaPull_eq Q 0 i
        rw [shiftPS_zero, shiftPS_zero] at hω
        change HahnSeries.C (cQ i) * (ptLaurentEmb Q 0 (omegaRatioFunc i) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) ((diskSpec Q).omegaPullPS 2))) = _
        rw [← hω, map_mul, ofPS_C]
      rw [h659, hrQ, hwQ, ← map_add, ← map_sub] at hEq
      exact ofPS_injective hEq
  let M3 : Matrix (Fin 3) (Fin 3) ℤ_[7] := Matrix.of fun r i => PowerSeries.coeff 0 ((diskSpec (Q3 r)).omegaPullPS i)
  have hZ : ∀ r : Fin 3, ∃ z : ℤ_[7], (∑ i : Fin 3, cQ i * (M3 r i : ℚ_[7])) = (z : ℚ_[7]) := fun r => by
    obtain ⟨gZ, _, hps⟩ := hpull_Q (Q3 r) ⟨(hQ3_valid r).1, (hQ3_valid r).2.1⟩ (hQ3_valid r).2.2
    refine ⟨PowerSeries.coeff 0 (gZ - PowerSeries.C 659 * nuPullPS k (Q3 r) ⟨(hQ3_valid r).1, (hQ3_valid r).2.1⟩), ?_⟩
    have hc0 := congrArg (PowerSeries.coeff 0) hps
    simp only [PowerSeries.coeff_map, map_sum, PowerSeries.coeff_C_mul] at hc0; exact hc0.symm
  obtain ⟨cZ, hcZ⟩ := exists_Z7_of_mulVec_Z7 M3 hQ3_det cQ hZ
  let α : Fin 3 → ℤ_[7] := fun i =>
    inv659Z7 * (cZ i - ∑ j : Fin L.length, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i)
  refine ⟨α, fun Q hQ hQL m => ?_⟩
  obtain ⟨gZ, hloc_m, hps⟩ := hpull_Q Q hQ hQL
  have hpsZ : gZ - PowerSeries.C 659 * nuPullPS k Q hQ =
      ∑ i : Fin 3, PowerSeries.C (cZ i) * (diskSpec Q).omegaPullPS i := by
    apply PowerSeries.ext; intro n; apply PadicInt.coe_inj.mp
    have hn := congrArg (PowerSeries.coeff n) hps
    simp only [PowerSeries.coeff_map, map_sum, PowerSeries.coeff_C_mul, hcZ] at hn
    exact hn.trans (by simp [PadicInt.coe_sum, PadicInt.coe_mul])
  have hgZ_eq : gZ = PowerSeries.C 659 * nuPullPS k Q hQ +
      ∑ i : Fin 3, PowerSeries.C (cZ i) * (diskSpec Q).omegaPullPS i := by
    linear_combination hpsZ
  have hint_gZ : intPS gZ m = 659 * intPS (nuPullPS k Q hQ) m + ∑ i : Fin 3, cZ i * intOmega Q i m := by
    rw [hgZ_eq, intPS_add, intPS_C_mul]; congr 1
    have hsum : ∀ (s : Finset (Fin 3)) (F : Fin 3 → PowerSeries ℤ_[7]),
        intPS (∑ i ∈ s, F i) m = ∑ i ∈ s, intPS (F i) m := fun s F => by
      induction s using Finset.induction_on with
      | empty =>
        have hz : ∀ n : ℕ, intPSCoeff 0 n * m ^ n = 0 := fun n => by cases n <;> simp [intPSCoeff, scaleDiv7Pow_zero]
        simp [intPS, hz]
      | insert a s ha ih => rw [Finset.sum_insert ha, intPS_add, ih, Finset.sum_insert ha]
    rw [hsum Finset.univ (fun i : Fin 3 => PowerSeries.C (cZ i) * (diskSpec Q).omegaPullPS i)]
    refine Finset.sum_congr rfl fun i _ => by rw [intPS_C_mul]; rfl
  have h659_eq := hloc_m m; rw [hint_gZ] at h659_eq
  have hmul : inv659Z7 * (659 : ℤ_[7]) = 1 := by rw [mul_comm]; exact mul_inv659Z7
  calc h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ (basisDiv0Q7 k)
      = inv659Z7 * (659 * h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ (basisDiv0Q7 k)) := by rw [← mul_assoc, hmul, one_mul]
    _ = inv659Z7 * (659 * intPS (nuPullPS k Q hQ) m +
          ∑ i : Fin 3, (cZ i - ∑ j : Fin L.length, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i) * intOmega Q i m) := by
        rw [h659_eq, add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 2; refine Finset.sum_congr rfl fun i _ => by ring
    _ = intPS (nuPullPS k Q hQ) m + ∑ i : Fin 3, α i * intOmega Q i m := by
        rw [mul_add, ← mul_assoc, hmul, one_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by dsimp only [α]; ring

private lemma omegaPull0_mod7_eq (Q : Disk11) (i : Fin 3) :
    PadicInt.toZMod (PowerSeries.coeff 0 ((diskSpec Q).omegaPullPS i)) =
      ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (diskOmega5 Q i).c0 := by
  rw [← toZMod_comp_toZModPow 5 (by omega)]
  exact congrArg (ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)) (congrArg ModSer5.c0 (toModSer5_omegaPullPS Q i))

private lemma det_omega0_V012 :
    PadicInt.toZMod (Matrix.of fun r i : Fin 3 =>
      PowerSeries.coeff 0 ((diskSpec ((![Disk11.V0, .V1, .V2] : Fin 3 → Disk11) r)).omegaPullPS i)).det ≠ 0 := by
  rw [RingHom.map_det]
  have hmat : PadicInt.toZMod.mapMatrix (Matrix.of fun r i : Fin 3 =>
      PowerSeries.coeff 0 ((diskSpec ((![Disk11.V0, .V1, .V2] : Fin 3 → Disk11) r)).omegaPullPS i)) =
      !![(3 : ZMod 7), 0, 6; 6, 0, 4; 2, 6, 1] := by
    ext r i; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, omegaPull0_mod7_eq]
    fin_cases r <;> fin_cases i <;> decide
  rw [hmat]; decide

private lemma det_omega0_P56V3 :
    PadicInt.toZMod (Matrix.of fun r i : Fin 3 =>
      PowerSeries.coeff 0 ((diskSpec ((![Disk11.P5, .P6, .V3] : Fin 3 → Disk11) r)).omegaPullPS i)).det ≠ 0 := by
  rw [RingHom.map_det]
  have hmat : PadicInt.toZMod.mapMatrix (Matrix.of fun r i : Fin 3 =>
      PowerSeries.coeff 0 ((diskSpec ((![Disk11.P5, .P6, .V3] : Fin 3 → Disk11) r)).omegaPullPS i)) =
      !![(4 : ZMod 7), 3, 4; 2, 4, 5; 2, 5, 6] := by
    ext r i; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, omegaPull0_mod7_eq]
    fin_cases r <;> fin_cases i <;> decide
  rw [hmat]; decide

private lemma basisTinyAList_disks (k : Fin 3) {t : Disk11 × ℤ_[7] × ℤ_[7]} (ht : t ∈ basisTinyAList k) :
    t.1 = .P1 ∨ t.1 = .P2 ∨ t.1 = .P3 := by
  fin_cases k
  all_goals
    simp only [basisTinyAList, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp

private lemma basisTinyBList_disks (k : Fin 3) {t : Disk11 × ℤ_[7] × ℤ_[7]} (ht : t ∈ basisTinyBList k) :
    t.1 = .V0 ∨ t.1 = .V1 ∨ t.1 = .V2 := by
  fin_cases k
  all_goals
    simp only [basisTinyBList, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp

private lemma exists_global_alphaBasis (k : Fin 3) :
    ∃ α : Fin 3 → ℤ_[7],
      ∀ (Q : Disk11) (hQ : Q ≠ .P0 ∧ Q ≠ basisDisk k) (m : ℤ_[7]),
        h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ (basisDiv0Q7 k) =
          intPS (nuPullPS k Q hQ) m + ∑ i : Fin 3, α i * intOmega Q i m := by
  obtain ⟨αA, hαA⟩ := exists_alpha_of_decomp k (basisTinyAList k) (basisUnitA k) (basisDiv0Q7_decompA k)
    (Or.inl fun t ht => by rcases basisTinyAList_disks k ht with h | h | h <;> rw [h] <;> decide)
    ![.V0, .V1, .V2]
    (fun r => ⟨by fin_cases r <;> decide, by fin_cases k <;> fin_cases r <;> decide,
      fun t ht => by rcases basisTinyAList_disks k ht with h | h | h <;> (rw [h]; fin_cases r <;> decide)⟩)
    det_omega0_V012
  obtain ⟨αB, hαB⟩ := exists_alpha_of_decomp k (basisTinyBList k) (basisUnitB k) (basisDiv0Q7_decompB k)
    (Or.inr fun t ht => by rcases basisTinyBList_disks k ht with h | h | h <;> rw [h] <;> decide)
    ![.P5, .P6, .V3]
    (fun r => ⟨by fin_cases r <;> decide, by fin_cases k <;> fin_cases r <;> decide,
      fun t ht => by rcases basisTinyBList_disks k ht with h | h | h <;> (rw [h]; fin_cases r <;> decide)⟩)
    det_omega0_P56V3
  have hα_eq : αA = αB := by
    let Q3 : Fin 3 → Disk11 := ![.P5, .P6, .V3]
    let M : Matrix (Fin 3) (Fin 3) ℤ_[7] := Matrix.of fun r i => divSeven (seven_dvd_intOmega (Q3 r) i 1)
    have hM_mod7 : PadicInt.toZMod.mapMatrix M =
        PadicInt.toZMod.mapMatrix (Matrix.of fun r i : Fin 3 => PowerSeries.coeff 0 ((diskSpec (Q3 r)).omegaPullPS i)) := by
      ext r i; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M]
      have h2 := toZModPow5_intPS ((diskSpec (Q3 r)).omegaPullPS i) 1
      have hdiv : (7 : ℤ_[7]) * divSeven (seven_dvd_intOmega (Q3 r) i 1) = intPS ((diskSpec (Q3 r)).omegaPullPS i) 1 :=
        seven_mul_divSeven (seven_dvd_intOmega (Q3 r) i 1)
      have hsub : (7 : ℤ_[7]) * (divSeven (seven_dvd_intOmega (Q3 r) i 1) -
          PowerSeries.coeff 0 ((diskSpec (Q3 r)).omegaPullPS i)) =
          intPS ((diskSpec (Q3 r)).omegaPullPS i) 1 - 7 * PowerSeries.coeff 0 ((diskSpec (Q3 r)).omegaPullPS i) := by
        rw [mul_sub, hdiv]
      have hd49 : (7 : ℤ_[7]) ^ 2 ∣
          intPS ((diskSpec (Q3 r)).omegaPullPS i) 1 - 7 * PowerSeries.coeff 0 ((diskSpec (Q3 r)).omegaPullPS i) := by
        rw [← toZModPow_eq_zero_iff_dvd_seven_pow 2]
        have hcast := congrArg (ZMod.castHom (by decide : 7 ^ 2 ∣ 7 ^ 5) (ZMod (7 ^ 2))) h2
        have hc2 : ∀ x : ℤ_[7], ZMod.castHom (by decide : 7 ^ 2 ∣ 7 ^ 5) (ZMod (7 ^ 2)) (PadicInt.toZModPow 5 x) =
            PadicInt.toZModPow 2 x := fun x =>
          congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 7) 2 5 (by omega))) x
        simp only [map_add, map_mul, map_ofNat, map_one, one_pow, mul_one, hc2] at hcast
        have h8428 : ((8428 : ℕ) : ZMod (7 ^ 2)) = 0 := by decide
        have h11319 : ((11319 : ℕ) : ZMod (7 ^ 2)) = 0 := by decide
        have h4802 : ((4802 : ℕ) : ZMod (7 ^ 2)) = 0 := by decide
        rw [show (8428 : ZMod (7 ^ 2)) = ((8428 : ℕ) : ZMod (7 ^ 2)) from rfl, h8428,
            show (11319 : ZMod (7 ^ 2)) = ((11319 : ℕ) : ZMod (7 ^ 2)) from rfl, h11319,
            show (4802 : ZMod (7 ^ 2)) = ((4802 : ℕ) : ZMod (7 ^ 2)) from rfl, h4802] at hcast
        rw [map_sub, map_mul, map_ofNat, hcast]; ring
      rw [← hsub, sq] at hd49
      have h7ne : (7 : ℤ_[7]) ≠ 0 := fun h => by have := congrArg (algebraMap ℤ_[7] ℚ_[7]) h; norm_num at this
      have hz := (toZMod_eq_zero_iff_dvd_seven _).mpr ((mul_dvd_mul_iff_left h7ne).mp hd49)
      rwa [map_sub, sub_eq_zero] at hz
    have hdetM : PadicInt.toZMod M.det ≠ 0 := by
      rw [RingHom.map_det, hM_mod7, ← RingHom.map_det]; exact det_omega0_P56V3
    have hker : M *ᵥ (αA - αB) = 0 := by
      funext r
      have hQr : Q3 r ≠ .P0 ∧ Q3 r ≠ basisDisk k :=
        ⟨by fin_cases r <;> decide, by fin_cases k <;> fin_cases r <;> decide⟩
      have hA := hαA (Q3 r) hQr (fun t ht => by rcases basisTinyAList_disks k ht with h | h | h <;> (rw [h]; fin_cases r <;> decide)) 1
      have hB := hαB (Q3 r) hQr (fun t ht => by rcases basisTinyBList_disks k ht with h | h | h <;> (rw [h]; fin_cases r <;> decide)) 1
      have hsum0 : ∑ i : Fin 3, (αA i - αB i) * intOmega (Q3 r) i 1 = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]; linear_combination hB - hA
      have h7ne : (7 : ℤ_[7]) ≠ 0 := fun h => by have := congrArg (algebraMap ℤ_[7] ℚ_[7]) h; norm_num at this
      apply mul_left_cancel₀ h7ne
      rw [Pi.zero_apply, mul_zero, Matrix.mulVec, dotProduct, Finset.mul_sum]
      simp only [Pi.sub_apply]
      have heq : ∑ i : Fin 3, (7 : ℤ_[7]) * (M r i * (αA i - αB i)) =
          ∑ i : Fin 3, (αA i - αB i) * intOmega (Q3 r) i 1 :=
        Finset.sum_congr rfl fun i _ => by
          dsimp only [M]; rw [Matrix.of_apply, ← mul_assoc, seven_mul_divSeven]; ring
      rw [heq]; exact hsum0
    let invM : Matrix (Fin 3) (Fin 3) ℤ_[7] := invOfToZModNeZero M.det hdetM • M.adjugate
    have hinvM : invM * M = 1 := by
      dsimp only [invM]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, invOfToZModNeZero_mul, one_smul]
    have h0 : αA - αB = 0 := by
      calc αA - αB = (1 : Matrix (Fin 3) (Fin 3) ℤ_[7]) *ᵥ (αA - αB) := (Matrix.one_mulVec _).symm
        _ = (invM * M) *ᵥ (αA - αB) := by rw [hinvM]
        _ = invM *ᵥ (M *ᵥ (αA - αB)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hker, Matrix.mulVec_zero]
    exact sub_eq_zero.mp h0
  refine ⟨αA, fun Q hQ m => ?_⟩
  by_cases hQ_A : Q = .P1 ∨ Q = .P2 ∨ Q = .P3
  · rw [hα_eq]
    exact hαB Q hQ (fun t ht heq => by
      rcases basisTinyBList_disks k ht with h | h | h <;> rcases hQ_A with rfl | rfl | rfl <;> rw [h] at heq <;> cases heq) m
  · push Not at hQ_A
    exact hαA Q hQ (fun t ht heq => by
      rcases basisTinyAList_disks k ht with h | h | h <;> rw [h] at heq
      · exact hQ_A.1 heq.symm
      · exact hQ_A.2.1 heq.symm
      · exact hQ_A.2.2 heq.symm) m

/-- Exact global holomorphic corrections `α_{k, i} ∈ ℤ_[7]` for `ν₁, ν₂, ν₄`. -/
noncomputable def alphaBasis (k : Fin 3) : Fin 3 → ℤ_[7] :=
  Classical.choose (exists_global_alphaBasis k)

/-- **Global Third-Kind Differential Theorem for `D₁, D₂, D₄`**:
For EVERY `k ∈ Fin 3`, EVERY disk `Q ∉ {P0, basisDisk k}`, and EVERY `m : ℤ_[7]`:
`h7LocQ7 (tinyDiv [(Q, m, 0)]) (basisDiv0Q7 k) = intPS (nuPullPS k Q hQ) m + ∑ i, alphaBasis k i * intOmega Q i m`! -/
theorem h7LocQ7_tiny_basisDiv (k : Fin 3) (Q : Disk11) (hQ : Q ≠ .P0 ∧ Q ≠ basisDisk k) (m : ℤ_[7]) :
    h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩ (basisDiv0Q7 k) =
      intPS (nuPullPS k Q hQ) m + ∑ i : Fin 3, alphaBasis k i * intOmega Q i m :=
  Classical.choose_spec (exists_global_alphaBasis k) Q hQ m

private lemma dlogRatio_mul_units (u v : (Stage2.QfFuncField ℚ_[7])ˣ) :
    dlogRatio (u * v : (Stage2.QfFuncField ℚ_[7])ˣ).val = dlogRatio u.val + dlogRatio v.val := by
  let ι := algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7])
  obtain ⟨a1, b1, hb1, h1⟩ := IsFractionRing.div_surjective (A := Stage2.QfAffRing ℚ_[7]) u.val
  obtain ⟨a2, b2, hb2, h2⟩ := IsFractionRing.div_surjective (A := Stage2.QfAffRing ℚ_[7]) v.val
  have hb1_ne : b1 ≠ 0 := nonZeroDivisors.ne_zero hb1
  have hb2_ne : b2 ≠ 0 := nonZeroDivisors.ne_zero hb2
  have ha1_ne : a1 ≠ 0 := fun h0 => u.ne_zero (by rw [← h1, h0, map_zero, zero_div])
  have ha2_ne : a2 ≠ 0 := fun h0 => v.ne_zero (by rw [← h2, h0, map_zero, zero_div])
  have hi_ne : ∀ x : Stage2.QfAffRing ℚ_[7], x ≠ 0 → ι x ≠ 0 := fun x hx h0 =>
    hx (Stage2.affToFuncField_injective ℚ_[7] (h0.trans (map_zero _).symm))
  have huv : (u * v : (Stage2.QfFuncField ℚ_[7])ˣ).val = ι (a1 * a2) / ι (b1 * b2) := by
    rw [Units.val_mul, ← h1, ← h2, map_mul, map_mul, div_mul_div_comm]
  rw [dlogRatio_eq_of_div u.ne_zero a1 b1 ha1_ne hb1_ne h1.symm,
      dlogRatio_eq_of_div v.ne_zero a2 b2 ha2_ne hb2_ne h2.symm,
      dlogRatio_eq_of_div (u * v).ne_zero (a1 * a2) (b1 * b2)
        (mul_ne_zero ha1_ne ha2_ne) (mul_ne_zero hb1_ne hb2_ne) huv]
  rw [jacAff_mul, jacAff_mul]
  simp only [map_add, map_mul]
  have hne1 : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a1 ≠ 0 := hi_ne a1 ha1_ne
  have hne2 : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) b1 ≠ 0 := hi_ne b1 hb1_ne
  have hne3 : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) a2 ≠ 0 := hi_ne a2 ha2_ne
  have hne4 : algebraMap (Stage2.QfAffRing ℚ_[7]) (Stage2.QfFuncField ℚ_[7]) b2 ≠ 0 := hi_ne b2 hb2_ne
  field_simp [hne1, hne2, hne3, hne4]; ring

private lemma dlogRatio_one_unit : dlogRatio ((1 : (Stage2.QfFuncField ℚ_[7])ˣ).val) = 0 := by
  have h := dlogRatio_mul_units 1 1
  rw [mul_one] at h; linear_combination -h

private lemma dlogRatio_pow_unit (g : (Stage2.QfFuncField ℚ_[7])ˣ) (n : ℕ) :
    dlogRatio ((g ^ n : (Stage2.QfFuncField ℚ_[7])ˣ).val) = (n : ℚ_[7]) • dlogRatio g.val := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_smul]; exact dlogRatio_one_unit
  | succ n ih =>
    rw [pow_succ, dlogRatio_mul_units, ih, Nat.cast_succ, add_smul, one_smul]

/-- **Pole-Cancelled Third-Kind Differential Theorem for `W_k = D_k + div(g)`**:
For EVERY `k ∈ Fin 3` and EVERY disk `Q ∉ {V0, V1, V2}` (in particular `P0, P1, P2, P4`),
if `W = D_k + div(g) = Wpos - Wneg` has `redDiv7 Wpos = redDiv7 Wneg = 0` at `diskPt7 Q`
and `(ν_k + dlog g) ω_2` pulls back to `nuW : PowerSeries ℤ_[7]`, then
`h7LocQ7 (tinyDiv [(Q, m, 0)]) W = intPS nuW m + ∑ i, alphaBasis k i * intOmega Q i m`! -/
theorem h7LocQ7_tiny_WBasis (k : Fin 3) (Q : Disk11)
    (hQ : Q ≠ .V0 ∧ Q ≠ .V1 ∧ Q ≠ .V2)
    (g : (Stage2.QfFuncField ℚ_[7])ˣ)
    (Wpos Wneg : Stage2.Div ℚ_[7]) (hWp_nn : 0 ≤ Wpos) (hWn_nn : 0 ≤ Wneg)
    (hW_eq : (basisDiv0Q7 k).1 + Stage2.divFuncRaw g = Wpos - Wneg)
    (hWp_red : redDiv7 Wpos (Stage2.ptPlace (diskPt7 Q)) = 0)
    (hWn_red : redDiv7 Wneg (Stage2.ptPlace (diskPt7 Q)) = 0)
    (nuW : PowerSeries ℤ_[7])
    (hnuW : ptLaurentEmb Q 0 (nuFunc k + dlogRatio g.val) *
        HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) ((diskSpec Q).omegaPullPS 2)) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) nuW))
    (m : ℤ_[7]) :
    h7LocQ7 ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩
      ⟨(basisDiv0Q7 k).1 + Stage2.divFuncRaw g,
        show Stage2.degDiv ((basisDiv0Q7 k).1 + Stage2.divFuncRaw g) = 0 by
          rw [map_add, (basisDiv0Q7 k).2, Stage2.degDiv_divFuncRaw, add_zero]⟩ =
      intPS nuW m + ∑ i : Fin 3, alphaBasis k i * intOmega Q i m := by
  let L := basisTinyBList k
  let f0 := basisUnitB k
  let f := f0 * g ^ (659 : ℕ)
  let W : Stage2.Div0 ℚ_[7] := ⟨(basisDiv0Q7 k).1 + Stage2.divFuncRaw g,
    show Stage2.degDiv ((basisDiv0Q7 k).1 + Stage2.divFuncRaw g) = 0 by
      rw [map_add, (basisDiv0Q7 k).2, Stage2.degDiv_divFuncRaw, add_zero]⟩
  have hQL : ∀ t ∈ L, t.1 ≠ Q := fun t ht => by
    rcases basisTinyBList_disks k ht with h | h | h <;> rw [h]
    · exact hQ.1.symm
    · exact hQ.2.1.symm
    · exact hQ.2.2.symm
  have hLB : ∀ t ∈ L, t.1 ∈ quadB.toFinset := fun t ht => by
    rcases basisTinyBList_disks k ht with h | h | h <;> rw [h] <;> decide
  have hfW : 659 • W.1 = tinyDiv L + Stage2.divFuncRaw f := by
    have h1 : 659 • (basisDiv0Q7 k).1 = tinyDiv L + Stage2.divFuncRaw f0 := basisDiv0Q7_decompB k
    have h2 : Stage2.divFuncRaw (g ^ (659 : ℕ)) = 659 • Stage2.divFuncRaw g := by
      ext v; simp [Stage2.divFuncRaw_apply, Stage2.ordAt_pow]
    dsimp only [W, f]
    rw [smul_add, h1, Stage2.divFuncRaw_mul, h2]; abel
  obtain ⟨cQ, hcQ0⟩ := basis_diff_holo k L f0 (basisDiv0Q7_decompB k)
  have hcQ : dlogRatio f.val + (∑ j : Fin L.length, rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2) -
      (659 : ℚ_[7]) • (nuFunc k + dlogRatio g.val) =
      ∑ i : Fin 3, algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (cQ i) * omegaRatioFunc i := by
    dsimp only [f]
    rw [dlogRatio_mul_units, dlogRatio_pow_unit, smul_add]
    linear_combination hcQ0
  let Lpos : Stage2.Div ℚ_[7] :=
    ∑ j : Fin L.length, Finsupp.single (Stage2.ptPlace (diskParamPt (L.get j).1 (L.get j).2.1)) (1 : ℤ)
  let Lneg : Stage2.Div ℚ_[7] :=
    ∑ j : Fin L.length, Finsupp.single (Stage2.ptPlace (diskParamPt (L.get j).1 (L.get j).2.2)) (1 : ℤ)
  have hLpos_nn : 0 ≤ Lpos := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr (by norm_num)
  have hLneg_nn : 0 ≤ Lneg := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr (by norm_num)
  have htinyL_eq : tinyDiv L = Lpos - Lneg := by
    rw [tinyDiv_eq_fin_sum]; simp only [Lpos, Lneg, Finset.sum_sub_distrib]
  let Dp : Stage2.Div ℚ_[7] := 659 • Wpos + Lneg
  let Dm : Stage2.Div ℚ_[7] := 659 • Wneg + Lpos
  have hDp_nn : 0 ≤ Dp := add_nonneg (nsmul_nonneg hWp_nn 659) hLneg_nn
  have hDm_nn : 0 ≤ Dm := add_nonneg (nsmul_nonneg hWn_nn 659) hLpos_nn
  have hf_sub : Stage2.divFuncRaw f = Dp - Dm := by
    have hW659 : 659 • W.1 = 659 • Wpos - 659 • Wneg := by
      dsimp only [W]; rw [hW_eq, smul_sub]
    dsimp only [Dp, Dm]
    have hsub : Stage2.divFuncRaw f = 659 • W.1 - tinyDiv L := eq_sub_of_add_eq' hfW.symm
    rw [hsub, hW659, htinyL_eq]; abel
  have hred_L : redDiv7 Lpos (Stage2.ptPlace (diskPt7 Q)) = 0 ∧
      redDiv7 Lneg (Stage2.ptPlace (diskPt7 Q)) = 0 := by
    have hsum_app : ∀ (s : Finset (Fin L.length)) (F : Fin L.length → Stage2.Div (ZMod 7))
        (u : Stage2.Place (ZMod 7)), (∑ x ∈ s, F x) u = ∑ x ∈ s, F x u := fun s F u => by
      induction s using Finset.cons_induction with | empty => simp | cons x s hx ihs => simp
    have hne_L : ∀ j : Fin L.length, Stage2.ptPlace (diskPt7 (L.get j).1) ≠ Stage2.ptPlace (diskPt7 Q) := fun j h =>
      hQL (L.get j) (List.get_mem L j) (diskPt7_injective (Stage2.ptPlace_injective (ZMod 7) h))
    constructor <;>
    · simp only [Lpos, Lneg, map_sum, redDiv7_ptPlace, redPt7_diskParamPt, hsum_app]
      exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hne_L j).symm
  have hQp : redDiv7 Dp (Stage2.ptPlace (diskPt7 Q)) = 0 := by
    simp only [Dp, map_add, map_nsmul, Finsupp.add_apply, Finsupp.smul_apply, hWp_red, hred_L.2, smul_zero, add_zero]
  have hQm : redDiv7 Dm (Stage2.ptPlace (diskPt7 Q)) = 0 := by
    simp only [Dm, map_add, map_nsmul, Finsupp.add_apply, Finsupp.smul_apply, hWn_red, hred_L.1, smul_zero, add_zero]
  obtain ⟨fQ_ps, hfQ_nz, hdlog_Q, hlog_Q⟩ := exists_unit_ps_on_disk f Dp Dm hDp_nn hDm_nn hf_sub Q hQp hQm
  let invFQ := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hfQ_nz)).unit⁻¹.1
  let gZ : PowerSeries ℤ_[7] := derivPS fQ_ps * invFQ +
    ∑ j : Fin L.length, rawThirdKindPullPS (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q (Ne.symm (hQL (L.get j) (List.get_mem L j)))
  have hps_Q : PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (gZ - PowerSeries.C 659 * nuW) =
      ∑ i : Fin 3, PowerSeries.C (cQ i) * PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) ((diskSpec Q).omegaPullPS i) := by
    let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
      (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
    have hEq := congrArg (fun x => ptLaurentEmb Q 0 x * ψ ((diskSpec Q).omegaPullPS 2)) hcQ
    rw [map_sub, map_add, map_sum, sub_mul, add_mul, Finset.sum_mul, map_sum, Finset.sum_mul, hdlog_Q] at hEq
    have h659 : ptLaurentEmb Q 0 ((659 : ℚ_[7]) • (nuFunc k + dlogRatio g.val)) * ψ ((diskSpec Q).omegaPullPS 2) =
        ψ (PowerSeries.C 659 * nuW) := by
      rw [Algebra.smul_def, map_mul, ptLaurentEmb_algebraMap_Q7, mul_assoc]
      have hnu' : ptLaurentEmb Q 0 (nuFunc k + dlogRatio g.val) * ψ ((diskSpec Q).omegaPullPS 2) = ψ nuW := hnuW
      rw [hnu', map_mul]
      exact congrArg (· * ψ nuW) (by
        change HahnSeries.C (659 : ℚ_[7]) =
          HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.C (659 : ℤ_[7])))
        rw [PowerSeries.map_C, ofPS_C, map_ofNat (algebraMap ℤ_[7] ℚ_[7]) 659])
    have hrQ : ∑ j : Fin L.length,
          ptLaurentEmb Q 0 (rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2) * ψ ((diskSpec Q).omegaPullPS 2) =
        ψ (∑ j : Fin L.length, rawThirdKindPullPS (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q
          (Ne.symm (hQL (L.get j) (List.get_mem L j)))) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      have h := ptLaurentEmb_rRaw_mul_omega2_disj (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q
        (Ne.symm (hQL (L.get j) (List.get_mem L j))) 0
      rw [shiftPS_zero, shiftPS_zero] at h; exact h
    have hwQ : ∑ i : Fin 3,
          ptLaurentEmb Q 0 (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (cQ i) * omegaRatioFunc i) *
            ψ ((diskSpec Q).omegaPullPS 2) =
        HahnSeries.ofPowerSeries ℤ ℚ_[7]
          (∑ i : Fin 3, PowerSeries.C (cQ i) * PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) ((diskSpec Q).omegaPullPS i)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ptLaurentEmb_algebraMap_Q7, mul_assoc]
      have hω := ptLaurentEmb_omegaPull_eq Q 0 i
      rw [shiftPS_zero, shiftPS_zero] at hω
      change HahnSeries.C (cQ i) * (ptLaurentEmb Q 0 (omegaRatioFunc i) *
        HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) ((diskSpec Q).omegaPullPS 2))) = _
      rw [← hω, map_mul, ofPS_C]
    rw [h659, hrQ, hwQ, ← map_add, ← map_sub] at hEq
    exact ofPS_injective hEq
  -- Identify `cQ` with `659 * alphaBasis k + ∑ hCoeffs` via the 3 invertible disks `P5, P6, V3`!
  let Q3 : Fin 3 → Disk11 := ![.P5, .P6, .V3]
  have hQ3_valid : ∀ r : Fin 3, (Q3 r ≠ .P0 ∧ Q3 r ≠ basisDisk k) ∧ (∀ t ∈ L, t.1 ≠ Q3 r) := fun r =>
    ⟨⟨by fin_cases r <;> decide, by fin_cases k <;> fin_cases r <;> decide⟩,
     fun t ht => by rcases basisTinyBList_disks k ht with h | h | h <;> (rw [h]; fin_cases r <;> decide)⟩
  have hcZ_eq : ∀ i : Fin 3, cQ i =
      (((659 : ℤ_[7]) * alphaBasis k i +
        ∑ j : Fin L.length, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i : ℤ_[7]) : ℚ_[7]) := by
    -- Pull back `hcQ0` on `Q3 = ![.P5, .P6, .V3]` to get `cZ` and equate to `659 * alphaBasis k + ∑ hCoeffs`!
    let M3 : Matrix (Fin 3) (Fin 3) ℤ_[7] := Matrix.of fun r i => PowerSeries.coeff 0 ((diskSpec (Q3 r)).omegaPullPS i)
    let Dp0 : Stage2.Div ℚ_[7] :=
      659 • Finsupp.single (Stage2.ptPlace (basisPtQ7 k)) (1 : ℤ) + Lneg
    let Dm0 : Stage2.Div ℚ_[7] :=
      659 • Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ) + Lpos
    have hDp0_nn : 0 ≤ Dp0 := add_nonneg (nsmul_nonneg (Finsupp.single_nonneg.mpr (by norm_num)) 659) hLneg_nn
    have hDm0_nn : 0 ≤ Dm0 := add_nonneg (nsmul_nonneg (Finsupp.single_nonneg.mpr (by norm_num)) 659) hLpos_nn
    have hf0_sub : Stage2.divFuncRaw f0 = Dp0 - Dm0 := by
      have hsub : Stage2.divFuncRaw f0 = 659 • (basisDiv0Q7 k).1 - tinyDiv L :=
        eq_sub_of_add_eq' (basisDiv0Q7_decompB k).symm
      rw [hsub, htinyL_eq]; dsimp only [Dp0, Dm0, basisDiv0Q7]; rw [smul_sub]; abel
    have hpull0 : ∀ r : Fin 3, ∃ g0 : PowerSeries ℤ_[7],
        (659 * h7LocQ7 ⟨tinyDiv [(Q3 r, 1, 0)], degDiv_tinyDiv _⟩ (basisDiv0Q7 k) =
          intPS g0 1 - ∑ i : Fin 3, (∑ j : Fin L.length, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i) * intOmega (Q3 r) i 1) ∧
        PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (g0 - PowerSeries.C 659 * nuPullPS k (Q3 r) (hQ3_valid r).1) =
          ∑ i : Fin 3, PowerSeries.C (cQ i) * PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) ((diskSpec (Q3 r)).omegaPullPS i) := by
      intro r
      have hsum_app : ∀ (s : Finset (Fin L.length)) (F : Fin L.length → Stage2.Div (ZMod 7))
          (u : Stage2.Place (ZMod 7)), (∑ x ∈ s, F x) u = ∑ x ∈ s, F x u := fun s F u => by
        induction s using Finset.cons_induction with | empty => simp | cons x s hx ihs => simp
      have hne_P0 : Stage2.ptPlace (diskPt7 .P0) ≠ Stage2.ptPlace (diskPt7 (Q3 r)) :=
        fun h => (hQ3_valid r).1.1 (diskPt7_injective (Stage2.ptPlace_injective (ZMod 7) h)).symm
      have hne_Bk : Stage2.ptPlace (diskPt7 (basisDisk k)) ≠ Stage2.ptPlace (diskPt7 (Q3 r)) :=
        fun h => (hQ3_valid r).1.2 (diskPt7_injective (Stage2.ptPlace_injective (ZMod 7) h)).symm
      have hne_Lr : ∀ j : Fin L.length, Stage2.ptPlace (diskPt7 (L.get j).1) ≠ Stage2.ptPlace (diskPt7 (Q3 r)) := fun j h =>
        (hQ3_valid r).2 (L.get j) (List.get_mem L j) (diskPt7_injective (Stage2.ptPlace_injective (ZMod 7) h))
      have hrp : redDiv7 Dp0 (Stage2.ptPlace (diskPt7 (Q3 r))) = 0 := by
        simp only [Dp0, Lneg, basisPtQ7_eq_diskParamPt, map_add, map_nsmul, map_sum, redDiv7_ptPlace, redPt7_diskParamPt,
          Finsupp.add_apply, Finsupp.smul_apply, hsum_app, Finsupp.single_eq_of_ne hne_Bk.symm, smul_zero, zero_add]
        exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hne_Lr j).symm
      have hrm : redDiv7 Dm0 (Stage2.ptPlace (diskPt7 (Q3 r))) = 0 := by
        dsimp only [Dm0]; rw [← ptPlace_diskParamPt_inf .P0]
        simp only [Lpos, infPlaceToDisk, map_add, map_nsmul, map_sum, redDiv7_ptPlace, redPt7_diskParamPt,
          Finsupp.add_apply, Finsupp.smul_apply, hsum_app, Finsupp.single_eq_of_ne hne_P0.symm, smul_zero, zero_add]
        exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hne_Lr j).symm
      obtain ⟨fps, hfnz, hdlog, hlog⟩ := exists_unit_ps_on_disk f0 Dp0 Dm0 hDp0_nn hDm0_nn hf0_sub (Q3 r) hrp hrm
      let invf := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr hfnz)).unit⁻¹.1
      let g0 : PowerSeries ℤ_[7] := derivPS fps * invf +
        ∑ j : Fin L.length, rawThirdKindPullPS (L.get j).1 (L.get j).2.1 (L.get j).2.2 (Q3 r) (Ne.symm ((hQ3_valid r).2 (L.get j) (List.get_mem L j)))
      refine ⟨g0, ?_, ?_⟩
      · let E : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(Q3 r, 1, 0)], degDiv_tinyDiv _⟩
        have hdisj_LE : ∀ t₁ ∈ L, ∀ t₂ ∈ tinyRepN 659 [(Q3 r, 1, 0)], t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ => by
          rw [List.mem_singleton.mp (mem_tinyRepN_iff ht₂)]; exact Ne.symm ((hQ3_valid r).2 t₁ ht₁)
        have hDE : Disjoint (basisDiv0Q7 k).1.support E.1.support := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          have h1 : v = Stage2.ptPlace (basisPtQ7 k) ∨ v = Stage2.Place.inf .P0 := by
            by_contra hnot; push Not at hnot; rw [Finsupp.mem_support_iff] at hv1; apply hv1
            simp only [basisDiv0Q7, Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2, sub_self]
          have h2 : v = Stage2.ptPlace (diskParamPt (Q3 r) 1) ∨ v = Stage2.ptPlace (diskParamPt (Q3 r) 0) := by
            by_contra hnot; push Not at hnot; rw [Finsupp.mem_support_iff] at hv2; apply hv2
            simp only [E, tinyDiv, add_zero, Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2, sub_self]
          rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
          · rw [basisPtQ7_eq_diskParamPt] at heq; exact (hQ3_valid r).1.2 (ptPlace_diskParamPt_inj heq).1.symm
          · rw [basisPtQ7_eq_diskParamPt] at heq; exact (hQ3_valid r).1.2 (ptPlace_diskParamPt_inj heq).1.symm
          · rw [← ptPlace_diskParamPt_inf .P0] at heq; exact (hQ3_valid r).1.1 (ptPlace_diskParamPt_inj heq).1.symm
          · rw [← ptPlace_diskParamPt_inf .P0] at heq; exact (hQ3_valid r).1.1 (ptPlace_diskParamPt_inj heq).1.symm
        have hL_E : Disjoint (tinyDiv L).support E.1.support :=
          disjoint_tinyDiv_support (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm ((hQ3_valid r).2 t₁ ht₁))
        have hE659 : 659 • E.1 = tinyDiv (tinyRepN 659 [(Q3 r, 1, 0)]) + Stage2.divFuncRaw 1 := by
          rw [Stage2.divFuncRaw_one, add_zero, tinyDiv_tinyRepN]
        have hE659_D : Disjoint (tinyDiv (tinyRepN 659 [(Q3 r, 1, 0)])).support (basisDiv0Q7 k).1.support := by
          rw [tinyDiv_tinyRepN]
          exact Disjoint.mono_left (fun v hv => by
            rw [Finsupp.mem_support_iff] at hv ⊢; simp only [Finsupp.smul_apply, nsmul_eq_mul] at hv
            exact fun h0 => hv (by rw [h0, mul_zero])) hDE.symm
        have hdisj_EL : ∀ t₁ ∈ tinyRepN 659 [(Q3 r, 1, 0)], ∀ t₂ ∈ L, t₂.1 ≠ t₁.1 :=
          fun t₁ ht₁ t₂ ht₂ => (hdisj_LE t₂ ht₂ t₁ ht₁).symm
        have hloc_eq : h7LocQ7 E (basisDiv0Q7 k) = h7Raw (basisDiv0Q7 k) L (tinyRepN 659 [(Q3 r, 1, 0)]) hdisj_LE f0 1 := by
          rw [h7LocQ7_eq_h7Raw_of_in_quadB hDE.symm hdisj_EL hLB hL_E hE659 (basisDiv0Q7_decompB k)]
          exact h7Raw_symm hDE.symm hdisj_EL hE659_D hL_E hE659 (basisDiv0Q7_decompB k)
        rw [hloc_eq]; unfold h7Raw
        have hev1 : Stage2.evalDiv (1 : (Stage2.QfFuncField ℚ_[7])ˣ) (basisDiv0Q7 k).1 = 1 := by
          unfold Stage2.evalDiv; refine Finset.prod_eq_one fun v _ => ?_
          change (Stage2.normRes v 1) ^ ((basisDiv0Q7 k).1 v) = 1; rw [Stage2.normRes_one, one_zpow]
        rw [hev1, log7_one, mul_zero, add_zero,
          pairTinyList_tinyRepN_right 659 L [(Q3 r, 1, 0)]
            (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm ((hQ3_valid r).2 t₁ ht₁)),
          tinyDiv_tinyRepN]
        have hord_fE : ∀ v ∈ E.1.support, Stage2.ordAt v f0 = 0 := fun v hv => by
          have hdisj_fE : Disjoint (Stage2.divFuncRaw f0).support E.1.support := by
            rw [eq_sub_of_add_eq' (basisDiv0Q7_decompB k).symm]
            refine Disjoint.mono_left (fun u hu => ?_) (Finset.disjoint_union_left.mpr ⟨hDE, hL_E⟩)
            rw [Finsupp.mem_support_iff] at hu; rw [Finset.mem_union]
            by_contra hnot; push Not at hnot
            exact hu (by
              have h1 := Finsupp.notMem_support_iff.mp hnot.1
              have h2 : (tinyDiv (basisTinyBList k)) u = 0 := Finsupp.notMem_support_iff.mp hnot.2
              simp only [Finsupp.sub_apply, Finsupp.smul_apply, h1, h2, smul_zero, sub_self])
          simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj_fE.symm hv)
        have hsm_log : log7 (Stage2.evalDiv f0 (659 • E.1)) = (659 : ℤ_[7]) * log7 (Stage2.evalDiv f0 E.1) := by
          have hsm : (659 : ℕ) • E.1 = (659 : ℤ) • E.1 := (natCast_zsmul E.1 659).symm
          rw [hsm, log7_evalDiv_zsmul (659 : ℤ) hord_fE]; simp
        rw [hsm_log, show ((659 : ℕ) : ℤ_[7]) = (659 : ℤ_[7]) from rfl]
        have hsimp : (659 : ℤ_[7]) * (inv659Z7 ^ 2 *
            ((659 : ℤ_[7]) * pairTinyList L [(Q3 r, 1, 0)]
              (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm ((hQ3_valid r).2 t₁ ht₁)) +
            (659 : ℤ_[7]) * log7 (Stage2.evalDiv f0 E.1))) =
            pairTinyList L [(Q3 r, 1, 0)]
              (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm ((hQ3_valid r).2 t₁ ht₁)) +
            log7 (Stage2.evalDiv f0 E.1) := by
          calc _ = ((659 : ℤ_[7]) * inv659Z7) ^ 2 * (pairTinyList L [(Q3 r, 1, 0)] _ + log7 (Stage2.evalDiv f0 E.1)) := by ring
            _ = _ := by rw [mul_inv659Z7, one_pow, one_mul]
        rw [hsimp, hlog 1]
        have hpair_eq : pairTinyList L [(Q3 r, 1, 0)]
            (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm ((hQ3_valid r).2 t₁ ht₁)) =
            ∑ j : Fin L.length, pairThirdKindAll (L.get j).1 (L.get j).2.1 (L.get j).2.2 (Q3 r)
              (Ne.symm ((hQ3_valid r).2 (L.get j) (List.get_mem L j))) 1 0 := by
          rw [pairTinyList, pairTinyList, add_zero]; exact pairTinySingle_eq_fin_sum' L (Q3 r) _ 1 0
        have hint_sum : ∀ {α : Type} (s : Finset α) (F : α → PowerSeries ℤ_[7]),
            intPS (∑ a ∈ s, F a) 1 = ∑ a ∈ s, intPS (F a) 1 := fun s F => by
          induction s using Finset.induction_on with
          | empty =>
            have hz : ∀ n : ℕ, intPSCoeff 0 n = 0 := fun n => by cases n <;> simp [intPSCoeff, scaleDiv7Pow_zero]
            simp [intPS, hz]
          | insert a s ha ih => rw [Finset.sum_insert ha, intPS_add, ih, Finset.sum_insert ha]
        have hptk : ∀ j : Fin L.length,
            pairThirdKindAll (L.get j).1 (L.get j).2.1 (L.get j).2.2 (Q3 r)
              (Ne.symm ((hQ3_valid r).2 (L.get j) (List.get_mem L j))) 1 0 =
            intPS (rawThirdKindPullPS (L.get j).1 (L.get j).2.1 (L.get j).2.2 (Q3 r)
              (Ne.symm ((hQ3_valid r).2 (L.get j) (List.get_mem L j)))) 1 -
            ∑ i : Fin 3, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i * intOmega (Q3 r) i 1 := fun j => by
          unfold pairThirdKindAll thirdKindPullPS
          rw [intPS_zero, sub_zero]
          have hsub_int : ∀ a b : PowerSeries ℤ_[7], intPS (a - b) 1 = intPS a 1 - intPS b 1 := fun a b => by
            have h := intPS_add (a - b) b 1; rw [sub_add_cancel] at h; linear_combination -h
          rw [hsub_int, hint_sum (Finset.univ : Finset (Fin 3)) (fun i : Fin 3 =>
            PowerSeries.C (hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i) * (diskSpec (Q3 r)).omegaPullPS i)]
          congr 1; refine Finset.sum_congr rfl fun i _ => by rw [intPS_C_mul]; rfl
        rw [hpair_eq]; simp_rw [hptk, Finset.sum_sub_distrib]; dsimp only [g0]
        rw [intPS_add, hint_sum (Finset.univ : Finset (Fin L.length)) (fun j : Fin L.length =>
          rawThirdKindPullPS (L.get j).1 (L.get j).2.1 (L.get j).2.2 (Q3 r) (Ne.symm ((hQ3_valid r).2 (L.get j) (List.get_mem L j))))]
        have hsw : ∑ j : Fin L.length, ∑ i : Fin 3, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i * intOmega (Q3 r) i 1 =
            ∑ i : Fin 3, (∑ j : Fin L.length, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i) * intOmega (Q3 r) i 1 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
        rw [hsw]; ring
      · let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
          (HahnSeries.ofPowerSeries ℤ ℚ_[7]).comp (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]))
        have hEq := congrArg (fun x => ptLaurentEmb (Q3 r) 0 x * ψ ((diskSpec (Q3 r)).omegaPullPS 2)) hcQ0
        rw [map_sub, map_add, map_sum, sub_mul, add_mul, Finset.sum_mul, map_sum, Finset.sum_mul, hdlog] at hEq
        have h659 : ptLaurentEmb (Q3 r) 0 ((659 : ℚ_[7]) • nuFunc k) * ψ ((diskSpec (Q3 r)).omegaPullPS 2) =
            ψ (PowerSeries.C 659 * nuPullPS k (Q3 r) (hQ3_valid r).1) := by
          rw [Algebra.smul_def, map_mul, ptLaurentEmb_algebraMap_Q7, mul_assoc,
            ptLaurentEmb_nuFunc_mul_omega2 k (Q3 r) (hQ3_valid r).1, map_mul]
          exact congrArg (· * ψ (nuPullPS k (Q3 r) (hQ3_valid r).1)) (by
            change HahnSeries.C (659 : ℚ_[7]) =
              HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.C (659 : ℤ_[7])))
            rw [PowerSeries.map_C, ofPS_C, map_ofNat (algebraMap ℤ_[7] ℚ_[7]) 659])
        have hrQ : ∑ j : Fin L.length,
              ptLaurentEmb (Q3 r) 0 (rRaw (L.get j).1 (L.get j).2.1 (L.get j).2.2) * ψ ((diskSpec (Q3 r)).omegaPullPS 2) =
            ψ (∑ j : Fin L.length, rawThirdKindPullPS (L.get j).1 (L.get j).2.1 (L.get j).2.2 (Q3 r)
              (Ne.symm ((hQ3_valid r).2 (L.get j) (List.get_mem L j)))) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          have h := ptLaurentEmb_rRaw_mul_omega2_disj (L.get j).1 (L.get j).2.1 (L.get j).2.2 (Q3 r)
            (Ne.symm ((hQ3_valid r).2 (L.get j) (List.get_mem L j))) 0
          rw [shiftPS_zero, shiftPS_zero] at h; exact h
        have hwQ : ∑ i : Fin 3,
              ptLaurentEmb (Q3 r) 0 (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) (cQ i) * omegaRatioFunc i) *
                ψ ((diskSpec (Q3 r)).omegaPullPS 2) =
            HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (∑ i : Fin 3, PowerSeries.C (cQ i) * PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) ((diskSpec (Q3 r)).omegaPullPS i)) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, ptLaurentEmb_algebraMap_Q7, mul_assoc]
          have hω := ptLaurentEmb_omegaPull_eq (Q3 r) 0 i
          rw [shiftPS_zero, shiftPS_zero] at hω
          change HahnSeries.C (cQ i) * (ptLaurentEmb (Q3 r) 0 (omegaRatioFunc i) *
            HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) ((diskSpec (Q3 r)).omegaPullPS 2))) = _
          rw [← hω, map_mul, ofPS_C]
        rw [h659, hrQ, hwQ, ← map_add, ← map_sub] at hEq
        exact ofPS_injective hEq
    have hZ : ∀ r : Fin 3, ∃ z : ℤ_[7], (∑ i : Fin 3, cQ i * (M3 r i : ℚ_[7])) = (z : ℚ_[7]) := fun r => by
      obtain ⟨g0, _, hps⟩ := hpull0 r
      refine ⟨PowerSeries.coeff 0 (g0 - PowerSeries.C 659 * nuPullPS k (Q3 r) (hQ3_valid r).1), ?_⟩
      have hc0 := congrArg (PowerSeries.coeff 0) hps
      simp only [PowerSeries.coeff_map, map_sum, PowerSeries.coeff_C_mul] at hc0; exact hc0.symm
    obtain ⟨cZ, hcZ⟩ := exists_Z7_of_mulVec_Z7 M3 det_omega0_P56V3 cQ hZ
    let αB : Fin 3 → ℤ_[7] := fun i =>
      inv659Z7 * (cZ i - ∑ j : Fin L.length, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i)
    let M : Matrix (Fin 3) (Fin 3) ℤ_[7] := Matrix.of fun r i => divSeven (seven_dvd_intOmega (Q3 r) i 1)
    have hM_mod7 : PadicInt.toZMod.mapMatrix M = PadicInt.toZMod.mapMatrix M3 := by
      ext r i; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, M3]
      have h2 := toZModPow5_intPS ((diskSpec (Q3 r)).omegaPullPS i) 1
      have hsub : (7 : ℤ_[7]) * (divSeven (seven_dvd_intOmega (Q3 r) i 1) -
          PowerSeries.coeff 0 ((diskSpec (Q3 r)).omegaPullPS i)) =
          intPS ((diskSpec (Q3 r)).omegaPullPS i) 1 - 7 * PowerSeries.coeff 0 ((diskSpec (Q3 r)).omegaPullPS i) := by
        rw [mul_sub, seven_mul_divSeven]; rfl
      have hd49 : (7 : ℤ_[7]) ^ 2 ∣
          intPS ((diskSpec (Q3 r)).omegaPullPS i) 1 - 7 * PowerSeries.coeff 0 ((diskSpec (Q3 r)).omegaPullPS i) := by
        rw [← toZModPow_eq_zero_iff_dvd_seven_pow 2]
        have hcast := congrArg (ZMod.castHom (by decide : 7 ^ 2 ∣ 7 ^ 5) (ZMod (7 ^ 2))) h2
        have hc2 : ∀ x : ℤ_[7], ZMod.castHom (by decide : 7 ^ 2 ∣ 7 ^ 5) (ZMod (7 ^ 2)) (PadicInt.toZModPow 5 x) =
            PadicInt.toZModPow 2 x := fun x =>
          congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 7) 2 5 (by omega))) x
        simp only [map_add, map_mul, map_ofNat, map_one, one_pow, mul_one, hc2] at hcast
        have h8428 : ((8428 : ℕ) : ZMod (7 ^ 2)) = 0 := by decide
        have h11319 : ((11319 : ℕ) : ZMod (7 ^ 2)) = 0 := by decide
        have h4802 : ((4802 : ℕ) : ZMod (7 ^ 2)) = 0 := by decide
        rw [show (8428 : ZMod (7 ^ 2)) = ((8428 : ℕ) : ZMod (7 ^ 2)) from rfl, h8428,
            show (11319 : ZMod (7 ^ 2)) = ((11319 : ℕ) : ZMod (7 ^ 2)) from rfl, h11319,
            show (4802 : ZMod (7 ^ 2)) = ((4802 : ℕ) : ZMod (7 ^ 2)) from rfl, h4802] at hcast
        rw [map_sub, map_mul, map_ofNat, hcast]; ring
      rw [← hsub, sq] at hd49
      have h7ne : (7 : ℤ_[7]) ≠ 0 := fun h => by have := congrArg (algebraMap ℤ_[7] ℚ_[7]) h; norm_num at this
      have hz := (toZMod_eq_zero_iff_dvd_seven _).mpr ((mul_dvd_mul_iff_left h7ne).mp hd49)
      rwa [map_sub, sub_eq_zero] at hz
    have hdetM : PadicInt.toZMod M.det ≠ 0 := by
      rw [RingHom.map_det, hM_mod7, ← RingHom.map_det]; exact det_omega0_P56V3
    have hker : M *ᵥ (αB - alphaBasis k) = 0 := by
      funext r
      obtain ⟨g0, hloc, hps⟩ := hpull0 r
      have hpsZ : g0 - PowerSeries.C 659 * nuPullPS k (Q3 r) (hQ3_valid r).1 =
          ∑ i : Fin 3, PowerSeries.C (cZ i) * (diskSpec (Q3 r)).omegaPullPS i := by
        apply PowerSeries.ext; intro n; apply PadicInt.coe_inj.mp
        have hn := congrArg (PowerSeries.coeff n) hps
        simp only [PowerSeries.coeff_map, map_sum, PowerSeries.coeff_C_mul, hcZ] at hn
        exact hn.trans (by simp [PadicInt.coe_sum, PadicInt.coe_mul])
      have hg0_eq : g0 = PowerSeries.C 659 * nuPullPS k (Q3 r) (hQ3_valid r).1 +
          ∑ i : Fin 3, PowerSeries.C (cZ i) * (diskSpec (Q3 r)).omegaPullPS i := by linear_combination hpsZ
      have hint_g0 : intPS g0 1 = 659 * intPS (nuPullPS k (Q3 r) (hQ3_valid r).1) 1 +
          ∑ i : Fin 3, cZ i * intOmega (Q3 r) i 1 := by
        rw [hg0_eq, intPS_add, intPS_C_mul]; congr 1
        have hsum : ∀ (s : Finset (Fin 3)) (F : Fin 3 → PowerSeries ℤ_[7]),
            intPS (∑ i ∈ s, F i) 1 = ∑ i ∈ s, intPS (F i) 1 := fun s F => by
          induction s using Finset.induction_on with
          | empty =>
            have hz : ∀ n : ℕ, intPSCoeff 0 n = 0 := fun n => by cases n <;> simp [intPSCoeff, scaleDiv7Pow_zero]
            simp [intPS, hz]
          | insert a s ha ih => rw [Finset.sum_insert ha, intPS_add, ih, Finset.sum_insert ha]
        rw [hsum Finset.univ (fun i : Fin 3 => PowerSeries.C (cZ i) * (diskSpec (Q3 r)).omegaPullPS i)]
        refine Finset.sum_congr rfl fun i _ => by rw [intPS_C_mul]; rfl
      rw [hint_g0] at hloc
      have hB : h7LocQ7 ⟨tinyDiv [(Q3 r, 1, 0)], degDiv_tinyDiv _⟩ (basisDiv0Q7 k) =
          intPS (nuPullPS k (Q3 r) (hQ3_valid r).1) 1 + ∑ i : Fin 3, αB i * intOmega (Q3 r) i 1 := by
        have hmul : inv659Z7 * (659 : ℤ_[7]) = 1 := by rw [mul_comm]; exact mul_inv659Z7
        calc _ = inv659Z7 * (659 * h7LocQ7 ⟨tinyDiv [(Q3 r, 1, 0)], degDiv_tinyDiv _⟩ (basisDiv0Q7 k)) := by rw [← mul_assoc, hmul, one_mul]
          _ = inv659Z7 * (659 * intPS (nuPullPS k (Q3 r) (hQ3_valid r).1) 1 +
                ∑ i : Fin 3, (cZ i - ∑ j : Fin L.length, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i) * intOmega (Q3 r) i 1) := by
              rw [hloc, add_sub_assoc, ← Finset.sum_sub_distrib]
              congr 2; refine Finset.sum_congr rfl fun i _ => by ring
          _ = intPS (nuPullPS k (Q3 r) (hQ3_valid r).1) 1 + ∑ i : Fin 3, αB i * intOmega (Q3 r) i 1 := by
              rw [mul_add, ← mul_assoc, hmul, one_mul, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun i _ => by dsimp only [αB]; ring
      have hA := h7LocQ7_tiny_basisDiv k (Q3 r) (hQ3_valid r).1 1
      have hsum0 : ∑ i : Fin 3, (αB i - alphaBasis k i) * intOmega (Q3 r) i 1 = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]; linear_combination hA - hB
      have h7ne : (7 : ℤ_[7]) ≠ 0 := fun h => by have := congrArg (algebraMap ℤ_[7] ℚ_[7]) h; norm_num at this
      apply mul_left_cancel₀ h7ne
      rw [Pi.zero_apply, mul_zero, Matrix.mulVec, dotProduct, Finset.mul_sum]
      simp only [Pi.sub_apply]
      have heq : ∑ i : Fin 3, (7 : ℤ_[7]) * (M r i * (αB i - alphaBasis k i)) =
          ∑ i : Fin 3, (αB i - alphaBasis k i) * intOmega (Q3 r) i 1 :=
        Finset.sum_congr rfl fun i _ => by dsimp only [M]; rw [Matrix.of_apply, ← mul_assoc, seven_mul_divSeven]; ring
      rw [heq]; exact hsum0
    let invM : Matrix (Fin 3) (Fin 3) ℤ_[7] := invOfToZModNeZero M.det hdetM • M.adjugate
    have hinvM : invM * M = 1 := by
      dsimp only [invM]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, invOfToZModNeZero_mul, one_smul]
    have hα_eq : αB = alphaBasis k := sub_eq_zero.mp <| by
      calc αB - alphaBasis k = (1 : Matrix (Fin 3) (Fin 3) ℤ_[7]) *ᵥ (αB - alphaBasis k) := (Matrix.one_mulVec _).symm
        _ = (invM * M) *ᵥ (αB - alphaBasis k) := by rw [hinvM]
        _ = invM *ᵥ (M *ᵥ (αB - alphaBasis k)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hker, Matrix.mulVec_zero]
    intro i
    rw [hcZ i]
    congr 1
    have h1 := congrFun hα_eq i
    dsimp only [αB] at h1
    have h2 := congrArg ((659 : ℤ_[7]) * ·) h1
    rw [← mul_assoc, mul_inv659Z7, one_mul] at h2
    linear_combination h2
  -- Now finish on disk `Q`!
  let cZ : Fin 3 → ℤ_[7] := fun i =>
    659 * alphaBasis k i + ∑ j : Fin L.length, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i
  have hpsZ : gZ - PowerSeries.C 659 * nuW =
      ∑ i : Fin 3, PowerSeries.C (cZ i) * (diskSpec Q).omegaPullPS i := by
    apply PowerSeries.ext; intro n; apply PadicInt.coe_inj.mp
    have hn := congrArg (PowerSeries.coeff n) hps_Q
    simp only [PowerSeries.coeff_map, map_sum, PowerSeries.coeff_C_mul, hcZ_eq] at hn
    exact hn.trans (by simp only [map_sum, PowerSeries.coeff_C_mul, PadicInt.coe_sum, PadicInt.coe_mul]; rfl)
  have hgZ_eq : gZ = PowerSeries.C 659 * nuW +
      ∑ i : Fin 3, PowerSeries.C (cZ i) * (diskSpec Q).omegaPullPS i := by linear_combination hpsZ
  have hint_sum : ∀ {α : Type} (s : Finset α) (F : α → PowerSeries ℤ_[7]),
      intPS (∑ a ∈ s, F a) m = ∑ a ∈ s, intPS (F a) m := fun s F => by
    induction s using Finset.induction_on with
    | empty =>
      have hz : ∀ n : ℕ, intPSCoeff 0 n = 0 := fun n => by cases n <;> simp [intPSCoeff, scaleDiv7Pow_zero]
      simp [intPS, hz]
    | insert a s ha ih => rw [Finset.sum_insert ha, intPS_add, ih, Finset.sum_insert ha]
  have hint_gZ : intPS gZ m = 659 * intPS nuW m + ∑ i : Fin 3, cZ i * intOmega Q i m := by
    rw [hgZ_eq, intPS_add, intPS_C_mul, hint_sum Finset.univ (fun i : Fin 3 => PowerSeries.C (cZ i) * (diskSpec Q).omegaPullPS i)]
    congr 1; refine Finset.sum_congr rfl fun i _ => by rw [intPS_C_mul]; rfl
  let E : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(Q, m, 0)], degDiv_tinyDiv _⟩
  have hW_not_mem : ∀ m' : ℤ_[7], Stage2.ptPlace (diskParamPt Q m') ∉ W.1.support := fun m' hm' => by
    have hpt_zero : ∀ (D : Stage2.Div ℚ_[7]), 0 ≤ D → redDiv7 D (Stage2.ptPlace (diskPt7 Q)) = 0 →
        D (Stage2.ptPlace (diskParamPt Q m')) = 0 := fun D hD hred => by
      by_contra hne
      have hpos : 0 < D (Stage2.ptPlace (diskParamPt Q m')) := lt_of_le_of_ne (hD _) (Ne.symm hne)
      have hsub : Finsupp.single (Stage2.ptPlace (diskParamPt Q m')) (1 : ℤ) ≤ D := fun u => by
        by_cases hu : u = Stage2.ptPlace (diskParamPt Q m')
        · subst hu; simp; omega
        · simp [Ne.symm hu]; exact hD u
      have hmono := redDiv7_nonneg (sub_nonneg.mpr hsub) (Stage2.ptPlace (diskPt7 Q))
      rw [Finsupp.zero_apply, map_sub, Finsupp.sub_apply, redDiv7_ptPlace, redPt7_diskParamPt, Finsupp.single_eq_same, hred] at hmono
      omega
    rw [Finsupp.mem_support_iff] at hm'; apply hm'
    change ((basisDiv0Q7 k).1 + Stage2.divFuncRaw g) (Stage2.ptPlace (diskParamPt Q m')) = 0
    rw [hW_eq, Finsupp.sub_apply, hpt_zero Wpos hWp_nn hWp_red, hpt_zero Wneg hWn_nn hWn_red, sub_self]
  have hDE : Disjoint W.1.support E.1.support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have h2 : v = Stage2.ptPlace (diskParamPt Q m) ∨ v = Stage2.ptPlace (diskParamPt Q 0) := by
      by_contra hnot; push Not at hnot; rw [Finsupp.mem_support_iff] at hv2; apply hv2
      simp only [E, tinyDiv, add_zero, Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2, sub_self]
    rcases h2 with rfl | rfl
    · exact hW_not_mem m hv1
    · exact hW_not_mem 0 hv1
  have hdisj_LE : ∀ t₁ ∈ L, ∀ t₂ ∈ tinyRepN 659 [(Q, m, 0)], t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ => by
    rw [List.mem_singleton.mp (mem_tinyRepN_iff ht₂)]; exact Ne.symm (hQL t₁ ht₁)
  have hL_E : Disjoint (tinyDiv L).support E.1.support :=
    disjoint_tinyDiv_support (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hQL t₁ ht₁))
  have hE659 : 659 • E.1 = tinyDiv (tinyRepN 659 [(Q, m, 0)]) + Stage2.divFuncRaw 1 := by
    rw [Stage2.divFuncRaw_one, add_zero, tinyDiv_tinyRepN]
  have hE659_D : Disjoint (tinyDiv (tinyRepN 659 [(Q, m, 0)])).support W.1.support := by
    rw [tinyDiv_tinyRepN]
    exact Disjoint.mono_left (fun v hv => by
      rw [Finsupp.mem_support_iff] at hv ⊢; simp only [Finsupp.smul_apply, nsmul_eq_mul] at hv
      exact fun h0 => hv (by rw [h0, mul_zero])) hDE.symm
  have hdisj_EL : ∀ t₁ ∈ tinyRepN 659 [(Q, m, 0)], ∀ t₂ ∈ L, t₂.1 ≠ t₁.1 :=
    fun t₁ ht₁ t₂ ht₂ => (hdisj_LE t₂ ht₂ t₁ ht₁).symm
  have hloc_eq : h7LocQ7 E W = h7Raw W L (tinyRepN 659 [(Q, m, 0)]) hdisj_LE f 1 := by
    rw [h7LocQ7_eq_h7Raw_of_in_quadB hDE.symm hdisj_EL hLB hL_E hE659 hfW]
    exact h7Raw_symm hDE.symm hdisj_EL hE659_D hL_E hE659 hfW
  have h659_eq : (659 : ℤ_[7]) * h7LocQ7 E W =
      intPS gZ m - ∑ i : Fin 3, (∑ j : Fin L.length, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i) * intOmega Q i m := by
    rw [hloc_eq]; unfold h7Raw
    have hev1 : Stage2.evalDiv (1 : (Stage2.QfFuncField ℚ_[7])ˣ) W.1 = 1 := by
      unfold Stage2.evalDiv; refine Finset.prod_eq_one fun v _ => ?_
      change (Stage2.normRes v 1) ^ (W.1 v) = 1; rw [Stage2.normRes_one, one_zpow]
    rw [hev1, log7_one, mul_zero, add_zero,
      pairTinyList_tinyRepN_right 659 L [(Q, m, 0)]
        (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hQL t₁ ht₁)),
      tinyDiv_tinyRepN]
    have hord_fE : ∀ v ∈ E.1.support, Stage2.ordAt v f = 0 := fun v hv => by
      have hdisj_fE : Disjoint (Stage2.divFuncRaw f).support E.1.support := by
        rw [eq_sub_of_add_eq' hfW.symm]
        refine Disjoint.mono_left (fun u hu => ?_) (Finset.disjoint_union_left.mpr ⟨hDE, hL_E⟩)
        rw [Finsupp.mem_support_iff] at hu; rw [Finset.mem_union]
        by_contra hnot; push Not at hnot
        exact hu (by simp [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2])
      simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj_fE.symm hv)
    have hsm_log : log7 (Stage2.evalDiv f (659 • E.1)) = (659 : ℤ_[7]) * log7 (Stage2.evalDiv f E.1) := by
      have hsm : (659 : ℕ) • E.1 = (659 : ℤ) • E.1 := (natCast_zsmul E.1 659).symm
      rw [hsm, log7_evalDiv_zsmul (659 : ℤ) hord_fE]; simp
    rw [hsm_log, show ((659 : ℕ) : ℤ_[7]) = (659 : ℤ_[7]) from rfl]
    have hsimp : (659 : ℤ_[7]) * (inv659Z7 ^ 2 *
        ((659 : ℤ_[7]) * pairTinyList L [(Q, m, 0)]
          (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hQL t₁ ht₁)) +
        (659 : ℤ_[7]) * log7 (Stage2.evalDiv f E.1))) =
        pairTinyList L [(Q, m, 0)]
          (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hQL t₁ ht₁)) +
        log7 (Stage2.evalDiv f E.1) := by
      calc _ = ((659 : ℤ_[7]) * inv659Z7) ^ 2 * (pairTinyList L [(Q, m, 0)] _ + log7 (Stage2.evalDiv f E.1)) := by ring
        _ = _ := by rw [mul_inv659Z7, one_pow, one_mul]
    rw [hsimp, hlog_Q m]
    have hpair_eq : pairTinyList L [(Q, m, 0)]
        (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hQL t₁ ht₁)) =
        ∑ j : Fin L.length, pairThirdKindAll (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q
          (Ne.symm (hQL (L.get j) (List.get_mem L j))) m 0 := by
      rw [pairTinyList, pairTinyList, add_zero]; exact pairTinySingle_eq_fin_sum' L Q _ m 0
    have hptk : ∀ j : Fin L.length,
        pairThirdKindAll (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q
          (Ne.symm (hQL (L.get j) (List.get_mem L j))) m 0 =
        intPS (rawThirdKindPullPS (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q
          (Ne.symm (hQL (L.get j) (List.get_mem L j)))) m -
        ∑ i : Fin 3, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i * intOmega Q i m := fun j => by
      unfold pairThirdKindAll thirdKindPullPS
      rw [intPS_zero, sub_zero]
      have hsub_int : ∀ a b : PowerSeries ℤ_[7], intPS (a - b) m = intPS a m - intPS b m := fun a b => by
        have h := intPS_add (a - b) b m; rw [sub_add_cancel] at h; linear_combination -h
      rw [hsub_int, hint_sum (Finset.univ : Finset (Fin 3)) (fun i : Fin 3 =>
        PowerSeries.C (hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i) * (diskSpec Q).omegaPullPS i)]
      congr 1; refine Finset.sum_congr rfl fun i _ => by rw [intPS_C_mul]; rfl
    rw [hpair_eq]; simp_rw [hptk, Finset.sum_sub_distrib]; dsimp only [gZ]
    rw [intPS_add, hint_sum (Finset.univ : Finset (Fin L.length)) (fun j : Fin L.length =>
      rawThirdKindPullPS (L.get j).1 (L.get j).2.1 (L.get j).2.2 Q (Ne.symm (hQL (L.get j) (List.get_mem L j))))]
    have hsw : ∑ j : Fin L.length, ∑ i : Fin 3, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i * intOmega Q i m =
        ∑ i : Fin 3, (∑ j : Fin L.length, hCoeffs (L.get j).1 (L.get j).2.1 (L.get j).2.2 i) * intOmega Q i m := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hsw]; ring
  rw [hint_gZ] at h659_eq
  have hmul : inv659Z7 * (659 : ℤ_[7]) = 1 := by rw [mul_comm]; exact mul_inv659Z7
  calc h7LocQ7 E W
      = inv659Z7 * (659 * h7LocQ7 E W) := by rw [← mul_assoc, hmul, one_mul]
    _ = inv659Z7 * (659 * intPS nuW m + ∑ i : Fin 3, (659 * alphaBasis k i) * intOmega Q i m) := by
        rw [h659_eq, add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 2; refine Finset.sum_congr rfl fun i _ => by dsimp only [cZ]; ring
    _ = intPS nuW m + ∑ i : Fin 3, alphaBasis k i * intOmega Q i m := by
        rw [mul_add, ← mul_assoc, hmul, one_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← mul_assoc, hmul, one_mul]

/-- Computable `ZMod (7^5)` inverse of a mod-7 unit via 4 Newton iterations. -/
def invMod5Tk (a : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  let a0 := (ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) a)⁻¹
  let x0 : ZMod (7 ^ 5) := (a0.val : ZMod (7 ^ 5))
  let x1 := x0 * (2 - a * x0)
  let x2 := x1 * (2 - a * x1)
  let x3 := x2 * (2 - a * x2)
  x3 * (2 - a * x3)

/-- Computable `ModSer5` inverse of a unit series. -/
def modSer5InvTk (s : ModSer5) : ModSer5 :=
  let i0 := invMod5Tk s.c0
  let r1 := -i0 * (s.c1 * i0)
  let r2 := -i0 * (s.c1 * r1 + s.c2 * i0)
  let r3 := -i0 * (s.c1 * r2 + s.c2 * r1 + s.c3 * i0)
  let r4 := -i0 * (s.c1 * r3 + s.c2 * r2 + s.c3 * r1 + s.c4 * i0)
  ⟨i0, r1, r2, r3, r4⟩

theorem toModSer5_psInv7 (u : PowerSeries ℤ_[7]) (hu : PadicInt.toZMod (PowerSeries.constantCoeff u) ≠ 0)
    (s : ModSer5) (hs : toModSer5 u = s) (hunit : s * modSer5InvTk s = 1) :
    toModSer5 (psInv7 u hu) = modSer5InvTk s := by
  have hm := congrArg toModSer5 (psInv7_mul u hu)
  rw [map_mul, map_one, hs] at hm
  calc toModSer5 (psInv7 u hu) = 1 * toModSer5 (psInv7 u hu) := (one_mul _).symm
    _ = (modSer5InvTk s * s) * toModSer5 (psInv7 u hu) := by rw [mul_comm (modSer5InvTk s), hunit]
    _ = modSer5InvTk s * (s * toModSer5 (psInv7 u hu)) := mul_assoc _ _ _
    _ = modSer5InvTk s := by rw [hm, mul_one]

/-- Computable mod-`7^5` pullback of `ν_k` on any non-infinite valid disk `Q ∉ {P0, P1, P2, basisDisk k}`. -/
def nuPull5 (k : Fin 3) (Q : Disk11) : ModSer5 :=
  let x := diskX5 Q
  let y := diskY5 Q
  let z := diskZ5 Q
  let u := ModSer5.ofConst (diskSign5 Q) * diskInvDQ5 Q
  match k with
  | 0 => y * (y - x) * modSer5InvTk z * u
  | 1 => -(x * y * modSer5InvTk z * u)
  | 2 =>
    let num := x * x - 3 * (x * z) + z * z;
    -(num * modSer5InvTk (y - z) * u)

theorem toModSer5_nuPullPS_of_ne_inf (k : Fin 3) (Q : Disk11) (hQ : Q ≠ .P0 ∧ Q ≠ basisDisk k)
    (h1 : Q ≠ .P1) (h2 : Q ≠ .P2) :
    toModSer5 (nuPullPS k Q hQ) = nuPull5 k Q := by
  have hsign : PadicInt.toZModPow 5 (diskSpec Q).sign = diskSign5 Q := by
    cases Q <;> simp [diskSpec, DiskSpec.sign, diskSign5]
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  have hi := toModSer5_invDQPS Q
  have hu : toModSer5 (PowerSeries.C (diskSpec Q).sign * (diskSpec Q).invDQPS) =
      ModSer5.ofConst (diskSign5 Q) * diskInvDQ5 Q := by
    rw [map_mul, toModSer5_C, hsign, hi]
  have hinvZ : diskZ5 Q * modSer5InvTk (diskZ5 Q) = 1 := by
    cases Q <;> first | exact absurd rfl hQ.1 | exact absurd rfl h1 | exact absurd rfl h2 | decide +kernel
  have hinvYZ : k = 2 → (diskY5 Q - diskZ5 Q) * modSer5InvTk (diskY5 Q - diskZ5 Q) = 1 := by
    rintro rfl
    cases Q <;> first | exact absurd rfl hQ.1 | exact absurd rfl hQ.2 | decide +kernel
  match k with
  | 0 =>
    dsimp only [nuPullPS, nuPull5]; rw [dite_eq_right h2]
    rw [map_mul, map_mul, map_mul, map_sub, hx, hy, hu, toModSer5_psInv7 _ _ (diskZ5 Q) hz hinvZ]
  | 1 =>
    dsimp only [nuPullPS, nuPull5]; rw [dite_eq_right h1]
    rw [map_neg, map_mul, map_mul, map_mul, hx, hy, hu, toModSer5_psInv7 _ _ (diskZ5 Q) hz hinvZ]
  | 2 =>
    dsimp only [nuPullPS, nuPull5]
    rw [map_neg, map_mul, map_mul, map_add, map_sub, map_pow, map_pow, map_mul, map_mul, map_ofNat,
      hx, hz, hu, toModSer5_psInv7 _ _ (diskY5 Q - diskZ5 Q) (by rw [map_sub, hy, hz]) (hinvYZ rfl)]
    ring

/-- Computable mod-`7^5` integral of a `ModSer5` at `m : ZMod (7^5)`. -/
def intModSer5 (s : ModSer5) (m : ZMod (7 ^ 5)) : ZMod (7 ^ 5) :=
  7 * s.c0 * m + 8428 * s.c1 * m ^ 2 + 11319 * s.c2 * m ^ 3 + 4802 * s.c3 * m ^ 4

theorem toZModPow5_intPS_eq_intModSer5 (f : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    PadicInt.toZModPow 5 (intPS f m) = intModSer5 (toModSer5 f) (PadicInt.toZModPow 5 m) :=
  toZModPow5_intPS f m

/-- Exact mod-`7^4` values of `alphaBasis k i` for `D₁, D₂, D₄`. -/
def alphaBasis4 (k i : Fin 3) : ZMod (7 ^ 4) :=
  (![![1126, 1316, 1755], ![598, 809, 951], ![2024, 810, 152]] : Fin 3 → Fin 3 → ZMod (7 ^ 4)) k i

private def h7BasisOnV5 (k s : Fin 3) : ZMod (7 ^ 5) :=
  let Q := diskB3B s
  let pairA := ∑ r : Fin 3,
    ModBiv4.evalDoubleInt5 (bidiff4_AB r s) 0 (chainCA k r : ZMod (7 ^ 5)) 1 0
  let logF := -((659 : ZMod (7 ^ 5)) * log7RatioDiskDiff5 1 L1_list5 L0_list5 Q 1 +
                chainALogDisk5 (chainFSteps5 k) (chainFWA5 k) Q 1)
  invMod5Tk 659 * (pairA + logF)

private lemma hL1_V_nz (s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 1 L1_list5 (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> decide +kernel

private lemma hL0_V_nz (s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 1 L0_list5 (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> decide +kernel

private lemma hu0_V_nz (s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 6 u0_cube_list5 (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> decide +kernel

private lemma huqA_V_nz (s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7) (evalListModSer5 4 uqA_list5 (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> decide +kernel

private lemma hstepD1_V_nz (s : Fin 3) (j : Fin 14) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListModSer5 6 (chainFSteps5 0 j) (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> fin_cases j <;> decide +kernel

private lemma hstepD2_V_nz (s : Fin 3) (j : Fin 14) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListModSer5 6 (chainFSteps5 1 j) (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> fin_cases j <;> decide +kernel

private lemma hstepD4_V_nz (s : Fin 3) (j : Fin 14) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListModSer5 6 (chainFSteps5 2 j) (diskB3B s)).c0 ≠ 0 := by
  fin_cases s <;> fin_cases j <;> decide +kernel

private lemma hWA_V_nz (k s : Fin 3) :
    ZMod.castHom (by decide : 7 ∣ 7 ^ 5) (ZMod 7)
      (evalListModSer5 4 (chainFWA5 k) (diskB3B s)).c0 ≠ 0 := by
  fin_cases k <;> fin_cases s <;> decide +kernel

private lemma hinv659_mod5 : PadicInt.toZModPow 5 inv659Z7 = invMod5Tk 659 := by
  have h1 := congrArg (PadicInt.toZModPow 5) mul_inv659Z7
  rw [map_mul, map_ofNat, map_one] at h1
  have h2 : (659 : ZMod (7 ^ 5)) * invMod5Tk 659 = 1 := by decide +kernel
  calc PadicInt.toZModPow 5 inv659Z7 = 1 * PadicInt.toZModPow 5 inv659Z7 := (one_mul _).symm
    _ = (invMod5Tk 659 * 659) * PadicInt.toZModPow 5 inv659Z7 := by rw [mul_comm (invMod5Tk 659), h2]
    _ = invMod5Tk 659 * (659 * PadicInt.toZModPow 5 inv659Z7) := mul_assoc _ _ _
    _ = invMod5Tk 659 := by rw [h1, mul_one]

private lemma toZModPow5_basisUnitA_log_V1 (k s : Fin 3) :
    PadicInt.toZModPow 5 (log7 (Stage2.evalDiv (basisUnitA k) (tinyDiv [(diskB3B s, 1, 0)]))) =
      -((659 : ZMod (7 ^ 5)) * log7RatioDiskDiff5 1 L1_list5 L0_list5 (diskB3B s) 1 +
        chainALogDisk5 (chainFSteps5 k) (chainFWA5 k) (diskB3B s) 1) := by
  let Q := diskB3B s
  have hE_neg : tinyDiv [(Q, 1, 0)] = (-1 : ℤ) • tinyDiv [(Q, 0, 1)] := by simp [tinyDiv]
  have h1_4 : PadicInt.toZModPow 4 (1 : ℤ_[7]) = ((1 : ℕ) : ZMod (7 ^ 4)) := by simp
  have hL1_ne : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L1_V1 ℤ_[7]) ≠ 0 := by rw [L1_Q7_eq]; exact L1_V1_Q7_ne_zero
  have hL0_ne : Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L0_V1 ℤ_[7]) ≠ 0 := by rw [L0_Q7_eq]; exact L0_V1_Q7_ne_zero
  have huL_eq : uL10Q7 =
      Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L1_V1 ℤ_[7])) hL1_ne /
      Stage2.toFuncFieldUnit 1 (Stage2.mapV 1 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.L0_V1 ℤ_[7])) hL0_ne := by
    unfold uL10Q7; exact congrArg₂ (· / ·) (toFuncFieldUnit_congr L1_Q7_eq.symm _ hL1_ne) (toFuncFieldUnit_congr L0_Q7_eq.symm _ hL0_ne)
  have hL10 := toZModPow5_log7_evalDiv_ratio_tiny1 L1_mod5 L0_mod5 hL1_ne hL0_ne Q h1_4
    (hL1_V_nz s) (hL0_V_nz s)
  rw [← huL_eq] at hL10
  have hch : (∀ v ∈ (tinyDiv [(Q, 0, 1)]).support, Stage2.ordAt v
      (match k with | 0 => chainResultD1.uChainA | 1 => chainResultD2.uChainA | 2 => chainResultD4.uChainA) = 0) ∧
      PadicInt.toZModPow 5 (log7 (Stage2.evalDiv
        (match k with | 0 => chainResultD1.uChainA | 1 => chainResultD2.uChainA | 2 => chainResultD4.uChainA)
        (tinyDiv [(Q, 0, 1)]))) = chainALogDisk5 (chainFSteps5 k) (chainFWA5 k) Q 1 := by
    fin_cases k
    · exact toZModPow5_log7_evalDiv_uChainA_tiny1 chainResultD1 Q h1_4 (hstepD1_V_nz s) (hu0_V_nz s) (hWA_V_nz 0 s) (huqA_V_nz s)
    · exact toZModPow5_log7_evalDiv_uChainA_tiny1 chainResultD2 Q h1_4 (hstepD2_V_nz s) (hu0_V_nz s) (hWA_V_nz 1 s) (huqA_V_nz s)
    · exact toZModPow5_log7_evalDiv_uChainA_tiny1 chainResultD4 Q h1_4 (hstepD4_V_nz s) (hu0_V_nz s) (hWA_V_nz 2 s) (huqA_V_nz s)
  have hord_pow : ∀ v ∈ (tinyDiv [(Q, 0, 1)]).support, Stage2.ordAt v (uL10Q7 ^ (659 : ℕ)) = 0 := fun v hv => by
    rw [Stage2.ordAt_pow, hL10.1 v hv, mul_zero]
  have hord_all : ∀ v ∈ (tinyDiv [(Q, 0, 1)]).support, Stage2.ordAt v (basisUnitA k) = 0 := fun v hv => by
    dsimp only [basisUnitA]; rw [Stage2.ordAt_mul, hord_pow v hv, hch.1 v hv, add_zero]
  rw [hE_neg, log7_evalDiv_zsmul (-1) hord_all]
  dsimp only [basisUnitA]
  rw [log7_evalDiv_mul hord_pow hch.1,
    show (uL10Q7 ^ (659 : ℕ)) = uL10Q7 ^ (659 : ℤ) from (zpow_natCast _ _).symm,
    log7_evalDiv_zpow hL10.1 659]
  rw [show ((-1 : ℤ) : ℤ_[7]) = -(1 : ℤ_[7]) from by norm_num, neg_one_mul, map_neg, map_add, map_mul,
    map_intCast, Int.cast_ofNat, hL10.2, hch.2]

private lemma toZModPow5_pairTinyA_gen (s : Fin 3) (a0 a1 a2 : ℤ_[7]) (ca0 ca1 ca2 : ℕ)
    (ha0 : PadicInt.toZModPow 4 a0 = ca0) (ha1 : PadicInt.toZModPow 4 a1 = ca1) (ha2 : PadicInt.toZModPow 4 a2 = ca2)
    (hd : ∀ t₁ ∈ [(Disk11.P1, 0, a0), (Disk11.P2, 0, a1), (Disk11.P3, 0, a2)], ∀ t₂ ∈ [(diskB3B s, 1, 0)], t₂.1 ≠ t₁.1) :
    PadicInt.toZModPow 5 (pairTinyList [(Disk11.P1, 0, a0), (Disk11.P2, 0, a1), (Disk11.P3, 0, a2)] [(diskB3B s, 1, 0)] hd) =
      ∑ r : Fin 3, ModBiv4.evalDoubleInt5 (bidiff4_AB r s) 0 ((![ca0, ca1, ca2] r : ℕ) : ZMod (7 ^ 5)) 1 0 := by
  have h1_4 : PadicInt.toZModPow 4 (1 : ℤ_[7]) = ((1 : ℕ) : ZMod (7 ^ 4)) := by simp
  have hpt : ∀ (D : Disk11) (hne : diskB3B s ≠ D) (a : ℤ_[7]) (ca : ℕ) (_ : PadicInt.toZModPow 4 a = ca),
      PadicInt.toZModPow 5 (pairThirdKindAll D 0 a (diskB3B s) hne 1 0) =
        ModBiv4.evalDoubleInt5 (toModBiv4 (bidiffBivPS D (diskB3B s) hne)) 0 (ca : ZMod (7 ^ 5)) 1 0 := fun D hne a ca ha => by
    have hneg : pairThirdKindAll D 0 a (diskB3B s) hne 1 0 = -pairThirdKindAll D 0 a (diskB3B s) hne 0 1 := by
      unfold pairThirdKindAll; ring
    rw [hneg, map_neg, toZModPow5_pairThirdKindAll_zero_left_right _ _ _ ha h1_4]
    simp only [ModBiv4.evalDoubleInt5, Nat.cast_one]; ring
  simp only [pairTinyList, pairTinySingle, add_zero, map_add,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hpt .P1 _ a0 ca0 ha0, hpt .P2 _ a1 ca1 ha1, hpt .P3 _ a2 ca2 ha2]
  fin_cases s
  · simp only [diskB3B, bidiff4_AB, toModBiv4_bidiffBivPS_P1_V0, toModBiv4_bidiffBivPS_P2_V0, toModBiv4_bidiffBivPS_P3_V0]; ring
  · simp only [diskB3B, bidiff4_AB, toModBiv4_bidiffBivPS_P1_V1, toModBiv4_bidiffBivPS_P2_V1, toModBiv4_bidiffBivPS_P3_V1]; ring
  · simp only [diskB3B, bidiff4_AB, toModBiv4_bidiffBivPS_P1_V2, toModBiv4_bidiffBivPS_P2_V2, toModBiv4_bidiffBivPS_P3_V2]; ring

private lemma toZModPow5_pairTinyA_V1 (k s : Fin 3)
    (hd : ∀ t₁ ∈ basisTinyAList k, ∀ t₂ ∈ [(diskB3B s, 1, 0)], t₂.1 ≠ t₁.1) :
    PadicInt.toZModPow 5 (pairTinyList (basisTinyAList k) [(diskB3B s, 1, 0)] hd) =
      ∑ r : Fin 3, ModBiv4.evalDoubleInt5 (bidiff4_AB r s) 0 (chainCA k r : ZMod (7 ^ 5)) 1 0 := by
  fin_cases k
  · exact (toZModPow5_pairTinyA_gen s _ _ _ _ _ _ chainResultD1.hmA0 chainResultD1.hmA1 chainResultD1.hmA2 hd).trans
      (by simp [chainCA, Fin.sum_univ_three])
  · exact (toZModPow5_pairTinyA_gen s _ _ _ _ _ _ chainResultD2.hmA0 chainResultD2.hmA1 chainResultD2.hmA2 hd).trans
      (by simp [chainCA, Fin.sum_univ_three])
  · exact (toZModPow5_pairTinyA_gen s _ _ _ _ _ _ chainResultD4.hmA0 chainResultD4.hmA1 chainResultD4.hmA2 hd).trans
      (by simp [chainCA, Fin.sum_univ_three])

private lemma h7LocQ7_tiny1_of_decomp659
    (D : Stage2.Div0 ℚ_[7]) (L : List (Disk11 × ℤ_[7] × ℤ_[7])) (f : (Stage2.QfFuncField ℚ_[7])ˣ)
    (Q : Disk11)
    (hDE : Disjoint D.1.support (tinyDiv [(Q, 1, 0)]).support)
    (hL_quad : ∀ t ∈ L, t.1 ∉ quadB.toFinset)
    (hL_ne : ∀ t ∈ L, t.1 ≠ Q)
    (hf : 659 • D.1 = tinyDiv L + Stage2.divFuncRaw f) :
    h7LocQ7 ⟨tinyDiv [(Q, 1, 0)], degDiv_tinyDiv _⟩ D =
      inv659Z7 * (pairTinyList L [(Q, 1, 0)]
        (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hL_ne t₁ ht₁)) +
        log7 (Stage2.evalDiv f (tinyDiv [(Q, 1, 0)]))) := by
  let E : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(Q, 1, 0)], degDiv_tinyDiv _⟩
  have hdisj_LE : ∀ t₁ ∈ L, ∀ t₂ ∈ tinyRepN 659 [(Q, 1, 0)], t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ => by
    rw [List.mem_singleton.mp (mem_tinyRepN_iff ht₂)]; exact Ne.symm (hL_ne t₁ ht₁)
  have hL_E : Disjoint (tinyDiv L).support E.1.support :=
    disjoint_tinyDiv_support fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hL_ne t₁ ht₁)
  have hE659 : 659 • E.1 = tinyDiv (tinyRepN 659 [(Q, 1, 0)]) + Stage2.divFuncRaw 1 := by
    rw [Stage2.divFuncRaw_one, add_zero, tinyDiv_tinyRepN]
  have hE659_D : Disjoint (tinyDiv (tinyRepN 659 [(Q, 1, 0)])).support D.1.support := by
    rw [tinyDiv_tinyRepN]
    exact Disjoint.mono_left (fun v hv => by
      rw [Finsupp.mem_support_iff] at hv ⊢; simp only [Finsupp.smul_apply, nsmul_eq_mul] at hv
      exact fun h0 => hv (by rw [h0, mul_zero])) hDE.symm
  have hloc : h7LocQ7 E D = h7Raw D L (tinyRepN 659 [(Q, 1, 0)]) hdisj_LE f 1 := by
    rw [h7LocQ7_symm]
    exact h7LocQ7_eq_h7Raw_of_disj_quadB hDE hdisj_LE hL_quad hL_E hE659_D hf hE659
  rw [hloc]; unfold h7Raw
  have hev1 : Stage2.evalDiv (1 : (Stage2.QfFuncField ℚ_[7])ˣ) D.1 = 1 := by
    unfold Stage2.evalDiv; refine Finset.prod_eq_one fun v _ => ?_
    change (Stage2.normRes v 1) ^ (D.1 v) = 1; rw [Stage2.normRes_one, one_zpow]
  rw [hev1, log7_one, mul_zero, add_zero,
    pairTinyList_tinyRepN_right 659 L [(Q, 1, 0)]
      (fun t₁ ht₁ t₂ ht₂ => by rw [List.mem_singleton.mp ht₂]; exact Ne.symm (hL_ne t₁ ht₁)),
    tinyDiv_tinyRepN]
  have hord_f : ∀ v ∈ E.1.support, Stage2.ordAt v f = 0 := fun v hv => by
    have hdisj_f : Disjoint (Stage2.divFuncRaw f).support E.1.support := by
      rw [eq_sub_of_add_eq' hf.symm]
      refine Disjoint.mono_left (fun u hu => ?_) (Finset.disjoint_union_left.mpr ⟨hDE, hL_E⟩)
      rw [Finsupp.mem_support_iff] at hu; rw [Finset.mem_union]
      by_contra hnot; push Not at hnot
      exact hu (by simp [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2])
    simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj_f.symm hv)
  have hsm_log : log7 (Stage2.evalDiv f (659 • E.1)) = (659 : ℤ_[7]) * log7 (Stage2.evalDiv f E.1) := by
    have hsm : (659 : ℕ) • E.1 = (659 : ℤ) • E.1 := (natCast_zsmul E.1 659).symm
    rw [hsm, log7_evalDiv_zsmul (659 : ℤ) hord_f]; simp
  rw [hsm_log, show ((659 : ℕ) : ℤ_[7]) = (659 : ℤ_[7]) from rfl]
  have hmul : inv659Z7 * (659 : ℤ_[7]) = 1 := by rw [mul_comm]; exact mul_inv659Z7
  calc inv659Z7 ^ 2 * ((659 : ℤ_[7]) * pairTinyList L [(Q, 1, 0)] _ + (659 : ℤ_[7]) * log7 (Stage2.evalDiv f E.1))
      = inv659Z7 * (inv659Z7 * 659) * (pairTinyList L [(Q, 1, 0)] _ + log7 (Stage2.evalDiv f E.1)) := by ring
    _ = inv659Z7 * (pairTinyList L [(Q, 1, 0)] _ + log7 (Stage2.evalDiv f E.1)) := by rw [hmul, mul_one]

private theorem toZModPow5_h7Loc_basis_on_V1 (k s : Fin 3) :
    PadicInt.toZModPow 5
      (h7LocQ7 ⟨tinyDiv [(diskB3B s, 1, 0)], degDiv_tinyDiv _⟩ (basisDiv0Q7 k)) =
      h7BasisOnV5 k s := by
  let Q := diskB3B s
  have hQ_ne_Bk : Q ≠ basisDisk k := by fin_cases k <;> fin_cases s <;> decide
  have hQ_ne_P0 : Q ≠ .P0 := by fin_cases s <;> decide
  have hQ_ne_A : ∀ t ∈ basisTinyAList k, t.1 ≠ Q := fun t ht => by
    rcases basisTinyAList_disks k ht with h | h | h <;> (rw [h]; fin_cases s <;> decide)
  have hDE : Disjoint (basisDiv0Q7 k).1.support (tinyDiv [(Q, 1, 0)]).support := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have h1 : v = Stage2.ptPlace (basisPtQ7 k) ∨ v = Stage2.Place.inf .P0 := by
      by_contra hnot; push Not at hnot; rw [Finsupp.mem_support_iff] at hv1
      apply hv1
      simp only [basisDiv0Q7, Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1,
        Finsupp.single_eq_of_ne hnot.2, sub_self]
    have h2 : v = Stage2.ptPlace (diskParamPt Q 1) ∨ v = Stage2.ptPlace (diskParamPt Q 0) := by
      by_contra hnot; push Not at hnot; rw [Finsupp.mem_support_iff] at hv2
      apply hv2
      simp only [tinyDiv, add_zero, Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1,
        Finsupp.single_eq_of_ne hnot.2, sub_self]
    rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
    · rw [basisPtQ7_eq_diskParamPt] at heq; exact hQ_ne_Bk (ptPlace_diskParamPt_inj heq).1.symm
    · rw [basisPtQ7_eq_diskParamPt] at heq; exact hQ_ne_Bk (ptPlace_diskParamPt_inj heq).1.symm
    · rw [← ptPlace_diskParamPt_inf .P0] at heq; exact hQ_ne_P0 (ptPlace_diskParamPt_inj heq).1.symm
    · rw [← ptPlace_diskParamPt_inf .P0] at heq; exact hQ_ne_P0 (ptPlace_diskParamPt_inj heq).1.symm
  rw [h7LocQ7_tiny1_of_decomp659 (basisDiv0Q7 k) (basisTinyAList k) (basisUnitA k) Q hDE
      (fun t ht => by rcases basisTinyAList_disks k ht with h | h | h <;> rw [h] <;> decide)
      hQ_ne_A (basisDiv0Q7_decompA k),
    map_mul, map_add, hinv659_mod5, toZModPow5_pairTinyA_V1 k s, toZModPow5_basisUnitA_log_V1 k s]
  rfl

private lemma seven_mul_eq_of_cast4 (a b : ZMod (7 ^ 5))
    (hab : ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4)) a =
           ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4)) b) :
    (7 : ZMod (7 ^ 5)) * a = (7 : ZMod (7 ^ 5)) * b := by
  have hz : ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4)) (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hd : (7 ^ 4 : ℕ) ∣ (a - b).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4))),
      ZMod.natCast_zmod_val]; exact hz
  rcases hd with ⟨q, hq⟩
  have h0 : (7 : ZMod (7 ^ 5)) * (a - b) = 0 := by
    have hcast : ((a - b).val : ZMod (7 ^ 5)) = a - b := ZMod.natCast_zmod_val (a - b)
    rw [← hcast, hq, Nat.cast_mul, ← mul_assoc,
      show (7 : ZMod (7 ^ 5)) * ((7 ^ 4 : ℕ) : ZMod (7 ^ 5)) = 0 by decide +kernel, zero_mul]
  rw [mul_sub] at h0; exact sub_eq_zero.mp h0

private lemma seven_mul_toZModPow5_eq_val4 (x : ℤ_[7]) :
    (7 : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 x =
      (7 : ZMod (7 ^ 5)) * ((PadicInt.toZModPow 4 x).val : ZMod (7 ^ 5)) := by
  apply seven_mul_eq_of_cast4
  have hc : ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4)) (PadicInt.toZModPow 5 x) =
      PadicInt.toZModPow 4 x :=
    congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 7) 4 5 (by omega))) x
  rw [hc, map_natCast, ZMod.natCast_zmod_val]

private def M4_V012 : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 4)) :=
  !![1291, 2387, 216; 307, 2128, 1376; 1479, 1504, 1100]

private theorem hcheck5_alphaBasis4 (k s : Fin 3) :
    h7BasisOnV5 k s - intModSer5 (nuPull5 k (diskB3B s)) 1 =
      ∑ j : Fin 3, ((alphaBasis4 k j).val : ZMod (7 ^ 5)) * ((7 : ZMod (7 ^ 5)) * ((M4_V012 s j).val : ZMod (7 ^ 5))) := by
  fin_cases k <;> fin_cases s <;> decide +kernel

/-- Exact mod-`7^4` identification of `alphaBasis k i` for `D₁, D₂, D₄`! -/
theorem toZModPow4_alphaBasis (k i : Fin 3) :
    PadicInt.toZModPow 4 (alphaBasis k i) = alphaBasis4 k i := by
  let Minv4 : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 4)) :=
    !![379, 2263, 1792; 319, 794, 2323; 401, 2099, 0]
  have hMinv : Minv4 * M4_V012 = 1 := by decide +kernel
  have hdiff0 : ∀ s : Fin 3,
      (7 : ZMod (7 ^ 5)) * (∑ j : Fin 3, M4_V012 s j * (PadicInt.toZModPow 4 (alphaBasis k j) - alphaBasis4 k j)).val = 0 := by
    intro s
    have hQ : diskB3B s ≠ .P0 ∧ diskB3B s ≠ basisDisk k :=
      ⟨by fin_cases s <;> decide, by fin_cases k <;> fin_cases s <;> decide⟩
    have h1 := congrArg (PadicInt.toZModPow 5) (h7LocQ7_tiny_basisDiv k (diskB3B s) hQ 1)
    rw [toZModPow5_h7Loc_basis_on_V1 k s, map_add, map_sum, toZModPow5_intPS_eq_intModSer5,
      toModSer5_nuPullPS_of_ne_inf k (diskB3B s) hQ (by fin_cases s <;> decide) (by fin_cases s <;> decide),
      map_one] at h1
    have hω_s : ∀ j : Fin 3, PadicInt.toZModPow 5 (intOmega (diskB3B s) j 1) =
        (7 : ZMod (7 ^ 5)) * ((M4_V012 s j).val : ZMod (7 ^ 5)) := fun j => by
      change PadicInt.toZModPow 5 (intPS ((diskSpec (diskB3B s)).omegaPullPS j) 1) = _
      rw [toZModPow5_intPS_eq_intModSer5, toModSer5_omegaPullPS, map_one]
      fin_cases s <;> fin_cases j <;> decide +kernel
    have hsum_eq : ∑ j : Fin 3, PadicInt.toZModPow 5 (alphaBasis k j) * ((7 : ZMod (7 ^ 5)) * ((M4_V012 s j).val : ZMod (7 ^ 5))) =
        ∑ j : Fin 3, ((alphaBasis4 k j).val : ZMod (7 ^ 5)) * ((7 : ZMod (7 ^ 5)) * ((M4_V012 s j).val : ZMod (7 ^ 5))) := by
      rw [← hcheck5_alphaBasis4 k s]
      have hterm : ∑ j : Fin 3, PadicInt.toZModPow 5 (alphaBasis k j * intOmega (diskB3B s) j 1) =
          ∑ j : Fin 3, PadicInt.toZModPow 5 (alphaBasis k j) * ((7 : ZMod (7 ^ 5)) * ((M4_V012 s j).val : ZMod (7 ^ 5))) :=
        Finset.sum_congr rfl fun j _ => by rw [map_mul, hω_s j]
      rw [← hterm]; linear_combination -h1
    have hsum7 : (7 : ZMod (7 ^ 5)) * (∑ j : Fin 3, ((M4_V012 s j).val : ZMod (7 ^ 5)) *
        (((PadicInt.toZModPow 4 (alphaBasis k j)).val : ZMod (7 ^ 5)) - ((alphaBasis4 k j).val : ZMod (7 ^ 5)))) = 0 := by
      rw [Finset.mul_sum]
      have hL : ∑ j : Fin 3, (7 : ZMod (7 ^ 5)) * (((M4_V012 s j).val : ZMod (7 ^ 5)) *
            (((PadicInt.toZModPow 4 (alphaBasis k j)).val : ZMod (7 ^ 5)) - ((alphaBasis4 k j).val : ZMod (7 ^ 5)))) =
          (∑ j : Fin 3, PadicInt.toZModPow 5 (alphaBasis k j) * ((7 : ZMod (7 ^ 5)) * ((M4_V012 s j).val : ZMod (7 ^ 5)))) -
          (∑ j : Fin 3, ((alphaBasis4 k j).val : ZMod (7 ^ 5)) * ((7 : ZMod (7 ^ 5)) * ((M4_V012 s j).val : ZMod (7 ^ 5)))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          linear_combination -((M4_V012 s j).val : ZMod (7 ^ 5)) * seven_mul_toZModPow5_eq_val4 (alphaBasis k j)
      rw [hL, hsum_eq, sub_self]
    rw [← hsum7]; apply seven_mul_eq_of_cast4
    simp only [map_natCast, map_sum, map_mul, map_sub, ZMod.natCast_zmod_val]
  have hmul0 : ∀ s : Fin 3, (M4_V012 *ᵥ fun j => PadicInt.toZModPow 4 (alphaBasis k j) - alphaBasis4 k j) s = 0 := fun s => by
    have h := hdiff0 s
    set z := (M4_V012 *ᵥ fun j => PadicInt.toZModPow 4 (alphaBasis k j) - alphaBasis4 k j) s
    change (7 : ZMod (7 ^ 5)) * (z.val : ZMod (7 ^ 5)) = 0 at h
    rw [show (7 : ZMod (7 ^ 5)) = ((7 : ℕ) : ZMod (7 ^ 5)) from rfl, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
    have hd : 7 ^ 4 ∣ z.val := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 7)).mp (by simpa [pow_succ'] using h)
    rw [← ZMod.natCast_zmod_val z, ZMod.natCast_eq_zero_iff]; exact hd
  have hv0 : (fun j => PadicInt.toZModPow 4 (alphaBasis k j) - alphaBasis4 k j) = 0 := by
    have hm : M4_V012 *ᵥ (fun j => PadicInt.toZModPow 4 (alphaBasis k j) - alphaBasis4 k j) = 0 := funext hmul0
    calc (fun j => PadicInt.toZModPow 4 (alphaBasis k j) - alphaBasis4 k j)
        = (1 : Matrix (Fin 3) (Fin 3) (ZMod (7 ^ 4))) *ᵥ _ := (Matrix.one_mulVec _).symm
      _ = (Minv4 * M4_V012) *ᵥ _ := by rw [hMinv]
      _ = Minv4 *ᵥ (M4_V012 *ᵥ _) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hm, Matrix.mulVec_zero]
  exact sub_eq_zero.mp (congrFun hv0 i)

end BdmtvSplitCartan13.Stage4

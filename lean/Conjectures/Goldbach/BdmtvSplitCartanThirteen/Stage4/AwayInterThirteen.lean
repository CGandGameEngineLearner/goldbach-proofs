import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterThirteenMid
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayInterAlgebraCore

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 (Bad Prime `q = 13`): Exact Away-Height Identities `inter13_Eclean1` & `inter13_Eclean2`

Uses `AwayInterThirteenCore` (`ptInter13`, `pairS13`, `gaussV13`, `v13_evalV_eq_pairS13`,
`v13_evalV_le_pairS13`, `v13_inter13_eq_pairS13_div`) and `AwayInterAlgebraCore` (`Eclean1`,
`Eclean2`, `div_cancel_Eclean1`, `div_cancel_Eclean2`, `Phi2_V`, `A2_V`, `Phi3_V`, `B2_V`,
`H_tan`, `qfPoly_tanLine_expand`) to prove:

1. `inter13_Eclean1 (P : QfPoint ℚ) (hNK : NotKnownRatPt P) :`
     `inter13 (ptDiff P (P0_pt ℚ)) (Eclean1 P) = padicValRat 13 (psi1PrimVal P)`
2. `inter13_Eclean2 (P : QfPoint ℚ) (hNK : NotKnownRatPt P) :`
     `inter13 (ptDiff P (P0_pt ℚ)) (Eclean2 P) = padicValRat 13 (psi2PrimVal P)`
-/

namespace BdmtvSplitCartan13.Stage4

open Stage2
open scoped Polynomial Classical
open Finsupp (single single_eq_same single_eq_of_ne single_nonneg support_single_subset support_add
  mem_support_iff notMem_support_iff)
open MvPolynomial (C X aeval monomial coeff_C_mul coeff_X coeff_sum coeff_map coeff_monomial
  eval_C eval_X eval_map eval₂_C eval₂_X aeval_C aeval_X algebraMap_eq C_ne_zero funext_iff)

private instance fact13_i13 (F : Type*) [Field F] [CharZero F] : Fact ((13 : F) ≠ 0) := ⟨by norm_num⟩

private noncomputable abbrev ιQbar : ℚ →+* Qbar := Rat.castHom Qbar
private abbrev aZQ : ℤ →+* ℚ := algebraMap ℤ ℚ

/-! ## Section 3: Multiplicative `pairS13` Identities for `D0_alt`, `tanResDiv`, `T2Div`, `T3DivPt` -/

private lemma ptInter13_P0_eq {Q : QfPoint Qbar} (q : PrimPt13 Q) :
    ptInter13 (P0_pt Qbar) Q = max (v13 (q.y : Qbar)) (v13 (q.z : Qbar)) := by
  let p0 : PrimPt13 (P0_pt Qbar) := ⟨1, 0, 0, by unfold qfPoly; ring, Or.inl (by simp), Or.inl one_ne_zero,
    by rw [coe_one13, coe_zero13]; unfold qfPoly; ring, by simp [P0_pt]⟩
  rw [ptInter13_eq_of_primPt13 p0 q]
  simp only [minVal3_13, p0, zero_mul, one_mul, sub_zero, zero_sub, coe_neg13,
    coe_zero13, map_zero, Valuation.map_neg, max_eq_right zero_le]
  exact max_comm _ _

private lemma ptInter13_P0_known :
    ptInter13 (P0_pt Qbar) (P1_pt Qbar) = 1 ∧
    ptInter13 (P0_pt Qbar) (P2_pt Qbar) = 1 ∧
    ptInter13 (P0_pt Qbar) (P4_pt Qbar) = 1 := by
  let p1 : PrimPt13 (P1_pt Qbar) := ⟨0, 1, 0, by unfold qfPoly; ring, Or.inr (Or.inl (by simp)),
    Or.inr (Or.inl one_ne_zero), by rw [coe_one13, coe_zero13]; unfold qfPoly; ring, by simp [P1_pt]⟩
  let p2 : PrimPt13 (P2_pt Qbar) := ⟨1, 1, 0, by unfold qfPoly; ring, Or.inl (by simp),
    Or.inl one_ne_zero, by rw [coe_one13, coe_zero13]; unfold qfPoly; ring, by simp [P2_pt]⟩
  let p4 : PrimPt13 (P4_pt Qbar) := ⟨1, 1, 1, by unfold qfPoly; ring, Or.inl (by simp),
    Or.inl one_ne_zero, by rw [coe_one13]; unfold qfPoly; ring, by simp [P4_pt]⟩
  exact ⟨by rw [ptInter13_P0_eq p1]; simp [p1],
    by rw [ptInter13_P0_eq p2]; simp [p2],
    by rw [ptInter13_P0_eq p4]; simp [p4]⟩

private lemma pairS13_sub_D0_alt {P : QfPoint ℚ} (hNK : NotKnownRatPt P)
    (p : PrimPt13 (mapPt ιQbar P)) :
    pairS13 (mapPt ιQbar P) (mapDiv ιQbar D0_alt) / pairS13 (P0_pt Qbar) (mapDiv ιQbar D0_alt) =
      v13 ((lineL1 p.x p.y p.z : O13) : Qbar) / v13 ((lineL0 p.x p.y p.z : O13) : Qbar) *
        ptInter13 (mapPt ιQbar P) (P0_pt Qbar) := by
  let PK := mapPt ιQbar P
  have hP_sm : redPt13 PK ≠ S13_pt := ratPt_redPt13_ne_S13_pt P
  have hP0_sm : redPt13 (P0_pt Qbar) ≠ S13_pt := by
    rw [show P0_pt Qbar = mapPt ιQbar (P0_pt ℚ) from (mapPt_P0 ιQbar).symm]; exact ratPt_redPt13_ne_S13_pt (P0_pt ℚ)
  have hL1_bar : mapV 1 ψ13 (linFormV1 (1 : O13) 1 1) ≠ 0 := by rw [mapV_linFormV1]; simp only [map_one]; exact linFormV1_111_ne_zero
  have hL0_bar : mapV 1 ψ13 (linFormV1 (0 : O13) 1 3) ≠ 0 := by rw [mapV_linFormV1, map_one]; exact lin_ne_zero_of_coords (Or.inr (Or.inl one_ne_zero))
  have hL1K : mapV 1 iO13 (linFormV1 (1 : O13) 1 1) ≠ 0 := by rw [mapV_linFormV1]; simp only [map_one]; exact linFormV1_111_ne_zero
  have hL0K : mapV 1 iO13 (linFormV1 (0 : O13) 1 3) ≠ 0 := by rw [mapV_linFormV1, map_one]; exact lin_ne_zero_of_coords (Or.inr (Or.inl one_ne_zero))
  have hmL1 : mapDiv ιQbar (divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ)) = divHom 1 (mapV 1 iO13 (linFormV1 (1 : O13) 1 1)) hL1K := by
    rw [mapDiv_divHom]; exact dHc13 _ hL1K (by simp [L1_V1, mapV_linFormV1])
  have hmL0 : mapDiv ιQbar (divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ)) = divHom 1 (mapV 1 iO13 (linFormV1 (0 : O13) 1 3)) hL0K := by
    rw [mapDiv_divHom]; exact dHc13 _ hL0K (by simp [L0_V1, mapV_linFormV1, map_ofNat])
  have hLp_ne : lineL1 p.x p.y p.z ≠ 0 ∧ lineL0 p.x p.y p.z ≠ 0 := by
    rcases Quotient.exists_rep P with ⟨t, rfl⟩
    obtain ⟨_, _, _, hL1, _, hL0, _, _, _⟩ := nine_factors_ne_zero t.hne t.hQ hNK
    rcases mkPt_eq_iff.mp p.hP with ⟨c, _, hx, hy, hz⟩
    refine ⟨fun h0 => hL1 (ιQbar.injective (by
        have hs : lineL1 (c * (p.x : Qbar)) (c * (p.y : Qbar)) (c * (p.z : Qbar)) = c * ((lineL1 p.x p.y p.z : O13) : Qbar) := by
          simp only [lineL1, coe_add13]; ring
        rw [← hx, ← hy, ← hz, h0, coe_zero13, mul_zero] at hs; simpa [lineL1] using hs)),
      fun h0 => hL0 (ιQbar.injective (by
        have hs : lineL0 (c * (p.x : Qbar)) (c * (p.y : Qbar)) (c * (p.z : Qbar)) = c * ((lineL0 p.x p.y p.z : O13) : Qbar) := by
          simp only [lineL0, coe_add13, coe_mul13, coe_three13]; ring
        rw [← hx, ← hy, ← hz, h0, coe_zero13, mul_zero] at hs; simpa [lineL0] using hs))⟩
  have hL1p_ev : evalV 1 (linFormV1 (1 : O13) 1 1) p.x p.y p.z = lineL1 p.x p.y p.z := by
    rw [evalV_linFormV1 _ _ _ _ _ _ p.hQ]; simp only [lineL1]; ring
  have hL0p_ev : evalV 1 (linFormV1 (0 : O13) 1 3) p.x p.y p.z = lineL0 p.x p.y p.z := by
    rw [evalV_linFormV1 _ _ _ _ _ _ p.hQ]; simp only [lineL0]; ring
  have hP_L1 : v13 ((lineL1 p.x p.y p.z : O13) : Qbar) = pairS13 PK (mapDiv ιQbar (divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ))) := by
    rw [hmL1, ← hL1p_ev]; exact v13_evalV_eq_pairS13 hL1_bar hL1K hP_sm p (hL1p_ev.symm ▸ hLp_ne.1)
  have hP_L0 : v13 ((lineL0 p.x p.y p.z : O13) : Qbar) = pairS13 PK (mapDiv ιQbar (divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ))) := by
    rw [hmL0, ← hL0p_ev]; exact v13_evalV_eq_pairS13 hL0_bar hL0K hP_sm p (hL0p_ev.symm ▸ hLp_ne.2)
  let p0 : PrimPt13 (P0_pt Qbar) := ⟨1, 0, 0, by unfold qfPoly; ring, Or.inl (by simp), Or.inl one_ne_zero,
    by rw [coe_one13, coe_zero13]; unfold qfPoly; ring, by simp [P0_pt]⟩
  have hL1_p0 : evalV 1 (linFormV1 (1 : O13) 1 1) p0.x p0.y p0.z = 1 := by
    rw [evalV_linFormV1 _ _ _ _ _ _ p0.hQ]; simp [p0]
  have hP0_L1 : pairS13 (P0_pt Qbar) (mapDiv ιQbar (divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ))) = 1 := by
    rw [hmL1, ← v13_evalV_eq_pairS13 hL1_bar hL1K hP0_sm p0 (by rw [hL1_p0]; exact one_ne_zero), hL1_p0,
      coe_one13, map_one]
  let R30 : Stage2.Div ℚ := divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ) - single (ptPlace (P0_pt ℚ)) 1
  have hL0_P0_1 : divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ) (ptPlace (P0_pt ℚ)) = 1 := by
    rw [ptPlace_P0]; have hQ : mapV 1 (Int.castRingHom ℚ) (linFormV1 0 1 3) = L0_V1 ℚ := by
      simp [L0_V1, mapV_linFormV1, map_zero, map_one, map_ofNat]
    rw [← dHc13 (hQ.symm ▸ L0_V1_ne_zero ℚ) (L0_V1_ne_zero ℚ) hQ]
    exact divHom_L0_P0_eq1 (F := ℚ) (hQ.symm ▸ L0_V1_ne_zero ℚ)
  have hP0_not_R30_red : redPt13 (P0_pt Qbar) ∉ redPts13 R30 := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨v, hv, hred⟩
    set Q := ptOfPlaceQbar v
    have hQ_ne_P0 : Q ≠ P0_pt Qbar := fun h0 => by
      have hv0 : v = ptPlace (P0_pt Qbar) := by rw [← ptPlace_ptOfPlaceQbar v]; exact congrArg ptPlace h0
      rw [hv0, show P0_pt Qbar = mapPt ιQbar (P0_pt ℚ) from (mapPt_P0 ιQbar).symm,
        mem_support_iff, mapDiv_ptPlace_apply_self] at hv
      have hR30_0 : R30 (ptPlace (P0_pt ℚ)) = 0 := by simp [R30, hL0_P0_1]
      exact hv (by simp [divPosPart, divNegPart, hR30_0])
    have hR30_nn : 0 ≤ R30 := fun w => by
      by_cases hw : w = ptPlace (P0_pt ℚ)
      · subst hw; simp [R30, hL0_P0_1]
      · simp [R30, single_eq_of_ne hw]; exact divHom_nonneg 1 _ _ w
    have hpos : 0 < divHom 1 (mapV 1 iO13 (linFormV1 (0 : O13) 1 3)) hL0K (ptPlace Q) := by
      rw [← hmL0]
      have hleR30 : R30 ≤ divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ) := fun w => by
        change divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ) w - single (ptPlace (P0_pt ℚ)) 1 w ≤ _
        have h0 : (0 : ℤ) ≤ single (ptPlace (P0_pt ℚ)) 1 w := single_nonneg.mpr (by norm_num) w
        omega
      have hle : mapDiv ιQbar R30 ≤ mapDiv ιQbar (divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ)) :=
        sub_nonneg.mp (by rw [← map_sub]; exact mapDiv_nonneg ιQbar (sub_nonneg.mpr hleR30))
      have h1 : (0 : ℤ) ≤ mapDiv ιQbar R30 (ptPlace Q) := div_nonneg_apply (mapDiv_nonneg ιQbar hR30_nn) (ptPlace Q)
      have hR30_posneg : divPosPart R30 + divNegPart R30 = R30 := by
        ext w; have hw : 0 ≤ R30 w := div_nonneg_apply hR30_nn w; simp [divPosPart, divNegPart, max_eq_left hw, max_eq_right (neg_nonpos.mpr hw)]
      rw [hR30_posneg] at hv
      have h2 : mapDiv ιQbar R30 (ptPlace Q) ≠ 0 := by rw [ptPlace_ptOfPlaceQbar]; exact mem_support_iff.mp hv
      have h3 : mapDiv ιQbar R30 (ptPlace Q) ≤ mapDiv ιQbar (divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ)) (ptPlace Q) := hle (ptPlace Q)
      omega
    rcases Quotient.exists_rep Q with ⟨t, ht⟩
    have hy3z : t.y + 3 * t.z = 0 := by
      rw [← ht] at hpos
      have hev := (divHom_ptPlace_pos_iff 1 _ hL0K t.x t.y t.z t.hne t.hQ).mp hpos
      rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ t.hQ] at hev
      simpa [coe_three13] using hev
    have htz : t.z ≠ 0 := fun hz0 => hQ_ne_P0 (by
      have hy0 : t.y = 0 := by rw [hz0, mul_zero, add_zero] at hy3z; exact hy3z
      have hx0 : t.x ≠ 0 := by rcases t.hne with h | h | h <;> [exact h; exact absurd hy0 h; exact absurd hz0 h]
      rw [← ht]; exact mkPt_eq_iff.mpr ⟨t.x, hx0, by ring, by simp [hy0], by simp [hz0]⟩)
    let a : Qbar := t.x / t.z
    have hyz : t.y / t.z = -3 := by field_simp [htz]; linear_combination hy3z
    have hQa : qfPoly a (-3) 1 = 0 := by
      have h := qfPoly_homog t.z⁻¹ t.x t.y t.z; rw [inv_mul_cancel₀ htz, t.hQ, mul_zero] at h
      simpa only [a, ← hyz, div_eq_inv_mul] using h
    have hva : v13 a ≤ 1 := v13_a_le_one_of_qfPoly_and_v13_b_le_one hQa (by
      have := O13.valuation_le_one (-3 : O13); rwa [coe_neg13, coe_three13] at this)
    let aO : O13 := ⟨a, (O13.valuation_le_one_iff a).mp hva⟩
    have hQO : qfPoly aO (-3) 1 = 0 := Subtype.ext (by
      rw [coe_zero13]
      change ((qfPoly aO (-3) 1 : O13) : Qbar) = 0
      simp only [qfPoly, coe_add13, coe_sub13, coe_neg13, coe_mul13, coe_pow13, coe_one13, coe_two13, coe_three13]
      exact hQa)
    have hQO_K : qfPoly (aO : Qbar) ((-3 : O13) : Qbar) 1 = 0 := by
      simpa [qfPoly, aO, coe_neg13, coe_three13] using hQa
    have hQ_aff : Q = mkAffPt (aO : Qbar) ((-3 : O13) : Qbar) hQO_K := by
      rw [← ht]; unfold mkAffPt; apply mkPt_eq_iff.mpr
      refine ⟨t.z, htz, by dsimp [aO, a]; field_simp [htz], ?_, by ring⟩
      rw [coe_neg13, coe_three13]; field_simp [htz]; linear_combination hy3z
    have hredQ : redPt13 Q = mkAffPt (ψ13 aO) (ψ13 (-3 : O13)) (by simpa [qfPoly, map_ofNat] using congrArg ψ13 hQO) := by
      rw [hQ_aff]; exact redPt13_mkPt_primitive hQO (Or.inr (Or.inr (by simp)))
    have hredP0 : redPt13 (P0_pt Qbar) = P0_pt k13 := by
      conv_lhs => rw [p0.hP]
      simpa [P0_pt, p0] using @redPt13_mkPt_primitive p0.x p0.y p0.z p0.hQ p0.hred p0.hneK p0.hQK
    rw [hredQ, hredP0] at hred
    rcases mkPt_eq_iff.mp hred with ⟨_, _, _, _, hz⟩; simp at hz
  have hP0_R30 : pairS13 (P0_pt Qbar) (mapDiv ιQbar R30) = 1 :=
    pairS13_mapDiv_eq_one_of_notMem_redPts13 hP0_not_R30_red
  have hnot_P_L1 : ptPlace PK ∉ (mapDiv ιQbar (divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ))).support := by
    rw [hmL1]; exact fun hm => hLp_ne.1 (Subtype.ext (by
      have hz := evalVZero_of_ptPlace_mem_divHom hL1K hm; dsimp only [PK] at hz
      rw [p.hP, evalVZero_mkPt, mapV_evalV_O13, hL1p_ev] at hz; exact hz))
  have hnot_P_L0 : ptPlace PK ∉ (mapDiv ιQbar (divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ))).support := by
    rw [hmL0]; exact fun hm => hLp_ne.2 (Subtype.ext (by
      have hz := evalVZero_of_ptPlace_mem_divHom hL0K hm; dsimp only [PK] at hz
      rw [p.hP, evalVZero_mkPt, mapV_evalV_O13, hL0p_ev] at hz; exact hz))
  have hnot_P_P0 : ptPlace PK ∉ (mapDiv ιQbar (single (ptPlace (P0_pt ℚ)) (1 : ℤ))).support := by
    rw [mapDiv_ptPlace, mapPt_P0, notMem_support_iff]
    exact single_eq_of_ne (fun h => hNK.1 (by have := congrArg (mapPt ιQbar) (rfl : P = P); exact (mapPt_injective ιQbar (ptPlace_injective Qbar h |>.trans (mapPt_P0 ιQbar).symm))))
  have hnot_P_R30 : ptPlace PK ∉ (mapDiv ιQbar R30).support := by
    dsimp only [R30]; rw [map_sub]; exact fun hm => by
      rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h1 | h2
      · exact hnot_P_L0 h1
      · exact hnot_P_P0 h2
  have hnot_P0_L1 : ptPlace (P0_pt Qbar) ∉ (mapDiv ιQbar (divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ))).support := by
    rw [hmL1]; exact fun hm => one_ne_zero (by
      have hz := evalVZero_of_ptPlace_mem_divHom hL1K hm
      rw [p0.hP, evalVZero_mkPt, mapV_evalV_O13, hL1_p0, coe_one13] at hz; exact hz)
  have hnot_P0_R30 : ptPlace (P0_pt Qbar) ∉ (mapDiv ιQbar R30).support := fun hm =>
    hP0_not_R30_red (by simpa [ptOfPlaceQbar_ptPlace] using mem_redPts13_of_support hm)
  have hD0_eq : mapDiv ιQbar D0_alt = mapDiv ιQbar (divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ)) - mapDiv ιQbar R30 := by
    dsimp only [D0_alt, R30]; rw [map_sub]
  have hP_R30 : pairS13 PK (mapDiv ιQbar R30) = v13 ((lineL0 p.x p.y p.z : O13) : Qbar) / ptInter13 PK (P0_pt Qbar) := by
    dsimp only [R30]; rw [map_sub, pairS13_sub hnot_P_L0 hnot_P_P0, ← hP_L0, mapDiv_ptPlace, mapPt_P0, pairS13_single_one]
  rw [hD0_eq, pairS13_sub hnot_P_L1 hnot_P_R30, pairS13_sub hnot_P0_L1 hnot_P0_R30,
    hP0_L1, hP0_R30, div_one, div_one, ← hP_L1, hP_R30, div_div_eq_mul_div, mul_div_right_comm]

private lemma divHom_eq_2P_add_2Q_13 {D : Stage2.Div Qbar} (hnn : 0 ≤ D) (hdeg : degDiv D = 4)
    {P Q : QfPoint Qbar} (hQP : Q ≠ P) (h2P : (2 : ℤ) ≤ D (ptPlace P)) (h2Q : (2 : ℤ) ≤ D (ptPlace Q)) :
    D = (2 : ℤ) • single (ptPlace P) 1 + single (ptPlace Q) 1 + single (ptPlace Q) 1 := by
  have hle := add_single_le (single_le_of_val hnn h2P)
    (by simp only [Finsupp.smul_apply, zsmul_eq_mul, single_eq_of_ne (fun h => hQP (ptPlace_injective Qbar h)), mul_zero]) h2Q
  have hsm : (2 : ℤ) • single (ptPlace P) (1 : ℤ) + single (ptPlace Q) 1 + single (ptPlace Q) 1 =
      (2 : ℤ) • single (ptPlace P) 1 + (2 : ℤ) • single (ptPlace Q) 1 := by
    ext u; simp only [Finsupp.add_apply, Finsupp.smul_apply, zsmul_eq_mul]; ring
  exact (eq_of_le_of_degDiv_eq (hsm.symm ▸ hle) (by rw [hdeg]; simp only [map_add, map_zsmul, degDiv_single, placeDeg_ptPlace]; norm_num)).symm

private lemma divHom_eq_2P_add_Q1_Q2_13 {D : Stage2.Div Qbar} (hnn : 0 ≤ D) (hdeg : degDiv D = 4)
    {P Q1 Q2 : QfPoint Qbar} (h1P : Q1 ≠ P) (h2P_ne : Q2 ≠ P) (h12 : Q1 ≠ Q2)
    (h2P : (2 : ℤ) ≤ D (ptPlace P)) (h1 : (1 : ℤ) ≤ D (ptPlace Q1)) (h2 : (1 : ℤ) ≤ D (ptPlace Q2)) :
    D = (2 : ℤ) • single (ptPlace P) 1 + single (ptPlace Q1) 1 + single (ptPlace Q2) 1 := by
  have h01 : ((2 : ℤ) • single (ptPlace P) (1 : ℤ)) (ptPlace Q1) = 0 := by
    simp only [Finsupp.smul_apply, zsmul_eq_mul, single_eq_of_ne (fun h => h1P (ptPlace_injective Qbar h)), mul_zero]
  have h02 : ((2 : ℤ) • single (ptPlace P) (1 : ℤ) + (1 : ℤ) • single (ptPlace Q1) 1 : Stage2.Div Qbar) (ptPlace Q2) = 0 := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, zsmul_eq_mul,
      single_eq_of_ne (fun h => h2P_ne (ptPlace_injective Qbar h)),
      single_eq_of_ne (fun h => h12 (ptPlace_injective Qbar h).symm), mul_zero, add_zero]
  have hle := add_single_le (add_single_le (single_le_of_val hnn h2P) h01 h1) h02 h2
  rw [one_smul, one_smul] at hle
  exact (eq_of_le_of_degDiv_eq hle (by rw [hdeg]; simp only [map_add, map_zsmul, degDiv_single, placeDeg_ptPlace]; norm_num)).symm

private lemma pairS13_sub_tanResDiv {P : QfPoint ℚ} (hNK : NotKnownRatPt P)
    (p : PrimPt13 (mapPt ιQbar P)) :
    ptPlace (mapPt ιQbar P) ∉ (mapDiv ιQbar (tanResDiv P)).support ∧
    ptPlace (P0_pt Qbar) ∉ (mapDiv ιQbar (tanResDiv P)).support ∧
    pairS13 (mapPt ιQbar P) (mapDiv ιQbar (tanResDiv P)) / pairS13 (P0_pt Qbar) (mapDiv ιQbar (tanResDiv P)) =
      v13 ((Hess_prim p.x p.y p.z : O13) : Qbar) / v13 ((qfDx p.x p.y p.z : O13) : Qbar) *
        (ptInter13 (mapPt ιQbar P) (P0_pt Qbar)) ^ 2 := by
  let PK := mapPt ιQbar P
  set x := p.x; set y := p.y; set z := p.z
  set qx := qfDx x y z; set qy := qfDy x y z; set qz := qfDz x y z; set H := Hess_prim x y z
  have hfac_ne : x ≠ 0 ∧ z ≠ 0 ∧ qx ≠ 0 ∧ H ≠ 0 := by
    rcases Quotient.exists_rep P with ⟨t, rfl⟩
    obtain ⟨hz, _, _, _, hH, _, hqx, _, _⟩ := nine_factors_ne_zero t.hne t.hQ hNK
    have hx := x_ne_zero_of_notKnownRatPt t.hne t.hQ hNK
    rcases mkPt_eq_iff.mp p.hP with ⟨c, _, hcx, hcy, hcz⟩
    have hto : ∀ {a : O13}, (a : Qbar) ≠ 0 → a ≠ 0 := fun ha h0 => ha (by rw [h0, coe_zero13])
    refine ⟨hto fun h0 => (map_ne_zero_iff ιQbar ιQbar.injective).mpr hx (by rw [hcx, h0, mul_zero]),
      hto fun h0 => (map_ne_zero_iff ιQbar ιQbar.injective).mpr hz (by rw [hcz, h0, mul_zero]),
      hto fun h0 => hqx (ιQbar.injective (by
        have hs : ιQbar (qfDx t.x t.y t.z) = c ^ 3 * (qx : Qbar) := by
          rw [map_qfDx, hcx, hcy, hcz, qfDx_homog, ← coe_qfDx13]
        rw [hs, h0, mul_zero, map_zero])),
      hto fun h0 => hH (ιQbar.injective (by
        have hs : ιQbar (Hess_prim t.x t.y t.z) = c ^ 6 * (H : Qbar) := by
          rw [map_Hess_prim, hcx, hcy, hcz, Hess_prim_homog, ← coe_Hess_prim13]
        rw [hs, h0, mul_zero, map_zero]))⟩
  obtain ⟨hx0, hz0, hqx0, hH0⟩ := hfac_ne
  have hLK_ne : linFormV1 (qx : Qbar) (qy : Qbar) (qz : Qbar) ≠ 0 := lin_ne_zero_of_coords (Or.inl (iO13_ne hqx0))
  have hdiv_tanK : mapDiv ιQbar (divHom 1 (tanLineV1 P) (tanLineV1_ne_zero P)) =
      divHom 1 (linFormV1 (qx : Qbar) (qy : Qbar) (qz : Qbar)) hLK_ne := by
    rcases Quotient.exists_rep P with ⟨t, rfl⟩
    rcases mkPt_eq_iff.mp p.hP with ⟨c, hc, hcx, hcy, hcz⟩
    have hLℚ : linFormV1 (qfDx t.x t.y t.z) (qfDy t.x t.y t.z) (qfDz t.x t.y t.z) ≠ 0 :=
      lin_ne_zero_of_coords (Or.inl (nine_factors_ne_zero t.hne t.hQ hNK).2.2.2.2.2.2.1)
    rw [show (⟦t⟧ : QfPoint ℚ) = mkPt t.x t.y t.z t.hne t.hQ from rfl, divHom_tanLineV1_eq t.hne t.hQ hLℚ, mapDiv_divHom]
    have hsc : mapV 1 ιQbar (linFormV1 (qfDx t.x t.y t.z) (qfDy t.x t.y t.z) (qfDz t.x t.y t.z)) =
        (c ^ 3) • linFormV1 (qx : Qbar) (qy : Qbar) (qz : Qbar) := by
      rw [mapV_linFormV1,
        show ιQbar (qfDx t.x t.y t.z) = c ^ 3 * (qx : Qbar) by rw [map_qfDx, hcx, hcy, hcz, qfDx_homog, ← coe_qfDx13],
        show ιQbar (qfDy t.x t.y t.z) = c ^ 3 * (qy : Qbar) by rw [map_qfDy, hcx, hcy, hcz, qfDy_homog, ← coe_qfDy13],
        show ιQbar (qfDz t.x t.y t.z) = c ^ 3 * (qz : Qbar) by rw [map_qfDz, hcx, hcy, hcz, qfDz_homog, ← coe_qfDz13],
        ← smul_linFormV1]
    exact (dHc13 _ (smul_ne_zero (pow_ne_zero 3 hc) hLK_ne) hsc).trans (divHom_smul 1 (pow_ne_zero 3 hc) hLK_ne)
  -- Factor tangent line over `Qbar` (`IsAlgClosed Qbar`!)
  let c13 : O13 := qy ^ 3 * x - 3 * qy ^ 3 * y + 4 * qy ^ 3 * z - 2 * qy ^ 2 * qz * x - 2 * qy ^ 2 * qz * y +
    9 * qy ^ 2 * qz * z + 2 * qy * qz ^ 2 * z - qz ^ 3 * x
  let c04 : O13 := qy ^ 4 + 3 * qy ^ 3 * qz + qy ^ 2 * qz ^ 2
  have hqx_eq : (qx : Qbar) = qfDx (x : Qbar) (y : Qbar) (z : Qbar) := map_qfDx iO13 x y z
  have hqy_eq : (qy : Qbar) = qfDy (x : Qbar) (y : Qbar) (z : Qbar) := map_qfDy iO13 x y z
  have hqz_eq : (qz : Qbar) = qfDz (x : Qbar) (y : Qbar) (z : Qbar) := map_qfDz iO13 x y z
  have hH_eq : (H : Qbar) = Hess_prim (x : Qbar) (y : Qbar) (z : Qbar) := map_Hess_prim iO13 x y z
  have htan_eval : ∀ s t : Qbar, qfPoly (s * (x : Qbar)) (s * (y : Qbar) - t * (qz : Qbar)) (s * (z : Qbar) + t * (qy : Qbar)) =
      t ^ 2 * (-((x : Qbar) ^ 2 * (H : Qbar)) * s ^ 2 + (c13 : Qbar) * s * t + (c04 : Qbar) * t ^ 2) := fun s t => by
    have hexp := qfPoly_tanLine_expand p.hQK s t; dsimp only at hexp
    rw [hqy_eq, hqz_eq, hH_eq, hexp]
    have hc13_eq : (c13 : Qbar) = (qy : Qbar) ^ 3 * (x : Qbar) - 3 * (qy : Qbar) ^ 3 * (y : Qbar) + 4 * (qy : Qbar) ^ 3 * (z : Qbar) -
        2 * (qy : Qbar) ^ 2 * (qz : Qbar) * (x : Qbar) - 2 * (qy : Qbar) ^ 2 * (qz : Qbar) * (y : Qbar) +
        9 * (qy : Qbar) ^ 2 * (qz : Qbar) * (z : Qbar) + 2 * (qy : Qbar) * (qz : Qbar) ^ 2 * (z : Qbar) - (qz : Qbar) ^ 3 * (x : Qbar) := by
      dsimp only [c13]
      simp only [coe_add13, coe_sub13, coe_mul13, coe_pow13, coe_two13, coe_three13, coe_four13, coe_nine13]
    have hc04_eq : (c04 : Qbar) = (qy : Qbar) ^ 4 + 3 * (qy : Qbar) ^ 3 * (qz : Qbar) + (qy : Qbar) ^ 2 * (qz : Qbar) ^ 2 := by
      dsimp only [c04]
      simp only [coe_add13, coe_mul13, coe_pow13, coe_three13]
    rw [hc13_eq, hc04_eq, hqy_eq, hqz_eq]
  obtain ⟨r1, r2, hQ_eval⟩ := tanLine_quad_roots (-((x : Qbar) ^ 2 * (H : Qbar))) (c13 : Qbar) (c04 : Qbar)
    (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (iO13_ne hx0)) (iO13_ne hH0)))
  have heulK : (x : Qbar) * (qx : Qbar) + (y : Qbar) * (qy : Qbar) + (z : Qbar) * (qz : Qbar) = 0 := by
    have := euler_qfPoly (x : Qbar) (y : Qbar) (z : Qbar); rw [p.hQK, mul_zero] at this
    rw [hqx_eq, hqy_eq, hqz_eq]; exact this
  have hmkQ : ∀ r : Qbar, r * (x : Qbar) ≠ 0 ∨ r * (y : Qbar) - (qz : Qbar) ≠ 0 ∨ r * (z : Qbar) + (qy : Qbar) ≠ 0 := fun r => by
    by_contra hall; push Not at hall
    have hr0 := (mul_eq_zero.mp hall.1).resolve_right (iO13_ne hx0)
    simp only [hr0, zero_mul, zero_sub, zero_add] at hall
    rw [hall.2.2, neg_eq_zero.mp hall.2.1, mul_zero, mul_zero, add_zero, add_zero] at heulK
    exact mul_ne_zero (iO13_ne hx0) (iO13_ne hqx0) heulK
  have hQ_r : ∀ r : Qbar, r = r1 ∨ r = r2 → qfPoly (r * (x : Qbar)) (r * (y : Qbar) - (qz : Qbar)) (r * (z : Qbar) + (qy : Qbar)) = 0 := fun r hr => by
    have h1 := htan_eval r 1; rw [one_mul, one_mul, hQ_eval r 1] at h1; rw [h1]; rcases hr with rfl | rfl <;> ring
  let Q1 : QfPoint Qbar := mkPt (r1 * (x : Qbar)) (r1 * (y : Qbar) - (qz : Qbar)) (r1 * (z : Qbar) + (qy : Qbar)) (hmkQ r1) (hQ_r r1 (Or.inl rfl))
  let Q2 : QfPoint Qbar := mkPt (r2 * (x : Qbar)) (r2 * (y : Qbar) - (qz : Qbar)) (r2 * (z : Qbar) + (qy : Qbar)) (hmkQ r2) (hQ_r r2 (Or.inr rfl))
  have hQ_ne_PK : ∀ (r : Qbar) (hQr : qfPoly (r * (x : Qbar)) (r * (y : Qbar) - (qz : Qbar)) (r * (z : Qbar) + (qy : Qbar)) = 0),
      mkPt (r * (x : Qbar)) (r * (y : Qbar) - (qz : Qbar)) (r * (z : Qbar) + (qy : Qbar)) (hmkQ r) hQr ≠ PK := fun r _ heq => by
    dsimp only [PK] at heq; rw [p.hP] at heq; rcases mkPt_eq_iff.mp heq with ⟨c, _, _, hy1, hz1⟩
    have : (y : Qbar) * (qy : Qbar) + (z : Qbar) * (qz : Qbar) = 0 := by
      linear_combination (by rw [hy1, hz1]; ring : (y : Qbar) * (r * (z : Qbar) + (qy : Qbar)) - (z : Qbar) * (r * (y : Qbar) - (qz : Qbar)) = 0)
    exact mul_ne_zero (iO13_ne hx0) (iO13_ne hqx0) (by linear_combination heulK - this)
  have hQ1_ne_PK := hQ_ne_PK r1 (hQ_r r1 (Or.inl rfl))
  have hQ2_ne_PK := hQ_ne_PK r2 (hQ_r r2 (Or.inr rfl))
  have hdiv_fac : divHom 1 (linFormV1 (qx : Qbar) (qy : Qbar) (qz : Qbar)) hLK_ne =
      (2 : ℤ) • single (ptPlace PK) 1 + single (ptPlace Q1) 1 + single (ptPlace Q2) 1 := by
    have hLL' : linFormV1 (qfDx (x : Qbar) (y : Qbar) (z : Qbar)) (qfDy (x : Qbar) (y : Qbar) (z : Qbar)) (qfDz (x : Qbar) (y : Qbar) (z : Qbar)) ≠ 0 := by
      rw [← hqx_eq, ← hqy_eq, ← hqz_eq]; exact hLK_ne
    have hdiv_eq' : divHom 1 (linFormV1 (qx : Qbar) (qy : Qbar) (qz : Qbar)) hLK_ne =
        divHom 1 (linFormV1 (qfDx (x : Qbar) (y : Qbar) (z : Qbar)) (qfDy (x : Qbar) (y : Qbar) (z : Qbar)) (qfDz (x : Qbar) (y : Qbar) (z : Qbar))) hLL' :=
      dHc13 hLK_ne hLL' (by rw [hqx_eq, hqy_eq, hqz_eq])
    have h2P : (2 : ℤ) ≤ divHom 1 (linFormV1 (qx : Qbar) (qy : Qbar) (qz : Qbar)) hLK_ne (ptPlace PK) := by
      dsimp only [PK]; rw [hdiv_eq', p.hP, ← divHom_tanLineV1_eq p.hneK p.hQK hLL']; exact tanLine_ord_ge_two _
    have hQ_on_L : ∀ (r : Qbar) (hQr : _), (1 : ℤ) ≤ divHom 1 (linFormV1 (qx : Qbar) (qy : Qbar) (qz : Qbar)) hLK_ne (ptPlace (mkPt _ _ _ (hmkQ r) hQr)) := fun r hQr => by
      have hp := (divHom_ptPlace_pos_iff 1 (linFormV1 (qx : Qbar) (qy : Qbar) (qz : Qbar)) hLK_ne _ _ _ (hmkQ r) hQr).mpr
        (by rw [evalV_linFormV1 _ _ _ _ _ _ hQr]; linear_combination r * heulK); omega
    have hdeg : degDiv (divHom 1 (linFormV1 (qx : Qbar) (qy : Qbar) (qz : Qbar)) hLK_ne) = 4 := by rw [degDiv_divHom]; norm_num
    by_cases hr12 : r1 = r2
    · rw [show Q2 = Q1 from mkPt_eq_iff.mpr ⟨1, one_ne_zero, by rw [hr12]; ring, by rw [hr12]; ring, by rw [hr12]; ring⟩]
      refine divHom_eq_2P_add_2Q_13 (divHom_nonneg 1 _ hLK_ne) hdeg hQ1_ne_PK h2P ?_
      rw [hdiv_eq']
      have hQ1' : qfPoly (r1 * (x : Qbar)) (r1 * (y : Qbar) - qfDz (x : Qbar) (y : Qbar) (z : Qbar))
          (r1 * (z : Qbar) + qfDy (x : Qbar) (y : Qbar) (z : Qbar)) = 0 := by
        rw [← hqy_eq, ← hqz_eq]; exact hQ_r r1 (Or.inl rfl)
      have hmk1' : r1 * (x : Qbar) ≠ 0 ∨ r1 * (y : Qbar) - qfDz (x : Qbar) (y : Qbar) (z : Qbar) ≠ 0 ∨
          r1 * (z : Qbar) + qfDy (x : Qbar) (y : Qbar) (z : Qbar) ≠ 0 := by
        rw [← hqy_eq, ← hqz_eq]; exact hmkQ r1
      rw [show Q1 = mkPt _ _ _ hmk1' hQ1' from mkPt_eq_iff.mpr ⟨1, one_ne_zero, by ring, by rw [hqz_eq]; ring, by rw [hqy_eq]; ring⟩]
      exact tanLine_double_root_ord2 p.hQK (iO13_ne hx0) (hqx_eq ▸ iO13_ne hqx0) hLL' hmk1' hQ1' fun t => by
        have h1 := htan_eval (r1 + t) 1; rw [one_mul, one_mul, hQ_eval (r1 + t) 1, ← hr12] at h1
        have h2 : qfPoly (r1 * (x : Qbar) + t * (x : Qbar)) (r1 * (y : Qbar) - qfDz (x : Qbar) (y : Qbar) (z : Qbar) + t * (y : Qbar))
            (r1 * (z : Qbar) + qfDy (x : Qbar) (y : Qbar) (z : Qbar) + t * (z : Qbar)) =
            qfPoly ((r1 + t) * (x : Qbar)) ((r1 + t) * (y : Qbar) - (qz : Qbar)) ((r1 + t) * (z : Qbar) + (qy : Qbar)) := by
          rw [← hqy_eq, ← hqz_eq]; congr 1 <;> ring
        rw [h2, h1, hH_eq]; ring
    · have hQ12 : Q1 ≠ Q2 := fun h => by
        rcases mkPt_eq_iff.mp h with ⟨c, _, _, hy1, hz1⟩
        have h2 : (r1 - r2) * ((y : Qbar) * (qy : Qbar) + (z : Qbar) * (qz : Qbar)) = 0 := by
          linear_combination (by rw [hy1, hz1]; ring :
            (r1 * (y : Qbar) - (qz : Qbar)) * (r2 * (z : Qbar) + (qy : Qbar)) -
            (r1 * (z : Qbar) + (qy : Qbar)) * (r2 * (y : Qbar) - (qz : Qbar)) = 0)
        rcases mul_eq_zero.mp h2 with hr | hyz
        · exact hr12 (sub_eq_zero.mp hr)
        · exact mul_ne_zero (iO13_ne hx0) (iO13_ne hqx0) (by linear_combination heulK - hyz)
      exact divHom_eq_2P_add_Q1_Q2_13 (divHom_nonneg 1 _ hLK_ne) hdeg hQ1_ne_PK hQ2_ne_PK hQ12 h2P
        (hQ_on_L r1 (hQ_r r1 (Or.inl rfl))) (hQ_on_L r2 (hQ_r r2 (Or.inr rfl)))
  have hT_eq : mapDiv ιQbar (tanResDiv P) = single (ptPlace Q1) 1 + single (ptPlace Q2) 1 := by
    rw [tanResDiv, map_sub, map_zsmul, mapDiv_ptPlace, hdiv_tanK, hdiv_fac]; abel
  have hQ_ne_P0 : ∀ R0 : QfPoint Qbar, R0 = Q1 ∨ R0 = Q2 → R0 ≠ P0_pt Qbar := fun R0 hR0 h0 => by
    have hpos : (0 : ℤ) < divHom 1 (linFormV1 (qx : Qbar) (qy : Qbar) (qz : Qbar)) hLK_ne (ptPlace (P0_pt Qbar)) := by
      rw [hdiv_fac, Finsupp.add_apply, Finsupp.add_apply]
      have h1 : (0 : ℤ) ≤ ((2 : ℤ) • single (ptPlace PK) (1 : ℤ)) (ptPlace (P0_pt Qbar)) := by
        simp only [Finsupp.smul_apply, zsmul_eq_mul]; exact mul_nonneg (by norm_num) (single_nonneg.mpr (by norm_num) _)
      have h2 : (0 : ℤ) ≤ single (ptPlace Q1) (1 : ℤ) (ptPlace (P0_pt Qbar)) := single_nonneg.mpr (by norm_num) _
      have h3 : (0 : ℤ) ≤ single (ptPlace Q2) (1 : ℤ) (ptPlace (P0_pt Qbar)) := single_nonneg.mpr (by norm_num) _
      rcases hR0 with rfl | rfl <;> rw [h0] at * <;> simp only [single_eq_same] at * <;> omega
    have h0' := (divHom_ptPlace_pos_iff 1 _ hLK_ne 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring)).mp hpos
    rw [evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)] at h0'
    exact iO13_ne hqx0 (by linear_combination h0')
  have hQ1_ne_P0 := hQ_ne_P0 Q1 (Or.inl rfl)
  have hQ2_ne_P0 := hQ_ne_P0 Q2 (Or.inr rfl)
  refine ⟨by rw [hT_eq, notMem_support_iff, Finsupp.add_apply,
      single_eq_of_ne (fun h => hQ1_ne_PK (ptPlace_injective Qbar h).symm),
      single_eq_of_ne (fun h => hQ2_ne_PK (ptPlace_injective Qbar h).symm), add_zero],
    by rw [hT_eq, notMem_support_iff, Finsupp.add_apply,
      single_eq_of_ne (fun h => hQ1_ne_P0 (ptPlace_injective Qbar h).symm),
      single_eq_of_ne (fun h => hQ2_ne_P0 (ptPlace_injective Qbar h).symm), add_zero], ?_⟩
  obtain ⟨q1⟩ := exists_primPt13 Q1
  obtain ⟨q2⟩ := exists_primPt13 Q2
  rcases mkPt_eq_iff.mp q1.hP.symm with ⟨c1, hc1, h1x, h1y, h1z⟩
  rcases mkPt_eq_iff.mp q2.hP.symm with ⟨c2, hc2, h2x, h2y, h2z⟩
  have h1x' : (q1.x : Qbar) = c1 * (r1 * (x : Qbar)) := h1x
  have h1y' : (q1.y : Qbar) = c1 * (r1 * (y : Qbar) - (qz : Qbar)) := h1y
  have h1z' : (q1.z : Qbar) = c1 * (r1 * (z : Qbar) + (qy : Qbar)) := h1z
  have h2x' : (q2.x : Qbar) = c2 * (r2 * (x : Qbar)) := h2x
  have h2y' : (q2.y : Qbar) = c2 * (r2 * (y : Qbar) - (qz : Qbar)) := h2y
  have h2z' : (q2.z : Qbar) = c2 * (r2 * (z : Qbar) + (qy : Qbar)) := h2z
  -- Gauss's lemma identity for `H_tan` over `Qbar`!
  let μ : Qbar := -((H : Qbar) / ((x : Qbar) ^ 2 * (qx : Qbar) * c1 * c2))
  let linY : O13 → O13 → MvPolynomial (Fin 2) Qbar := fun a b => C (a : Qbar) * X 0 + C (b : Qbar) * X 1
  let HK : MvPolynomial (Fin 2) Qbar := H_tan (C (qx : Qbar)) (C (qy : Qbar)) (C (qz : Qbar)) (X 0) (X 1)
  let RHS0 : MvPolynomial (Fin 2) Qbar := linY y z ^ 2 * linY q1.y q1.z * linY q2.y q2.z
  have hpolyK : HK = C μ * RHS0 := funext_iff.mpr fun f => by
    rw [map_mul, eval_C]
    set u := f 0; set v := f 1
    have hevH : MvPolynomial.eval f HK = H_tan (qx : Qbar) (qy : Qbar) (qz : Qbar) u v := by
      simpa [HK, u, v] using map_H_tan13 (MvPolynomial.eval f) (C (qx : Qbar)) (C (qy : Qbar)) (C (qz : Qbar)) (X 0) (X 1)
    have hevR : MvPolynomial.eval f RHS0 = ((y : Qbar) * u + (z : Qbar) * v) ^ 2 *
        ((q1.y : Qbar) * u + (q1.z : Qbar) * v) * ((q2.y : Qbar) * u + (q2.z : Qbar) * v) := by
      simp [RHS0, linY, u, v]
    rw [hevH, hevR]
    set s := -u * (qz : Qbar) + v * (qy : Qbar); set t := -(u * (y : Qbar) + v * (z : Qbar))
    have hQeq : qfPoly (s * (x : Qbar)) (s * (y : Qbar) - t * (qz : Qbar)) (s * (z : Qbar) + t * (qy : Qbar)) =
        (x : Qbar) ^ 4 * (qx : Qbar) * H_tan (qx : Qbar) (qy : Qbar) (qz : Qbar) u v := by
      rw [show s * (x : Qbar) = (x : Qbar) * (-u * (qz : Qbar) + v * (qy : Qbar)) by ring,
        show s * (y : Qbar) - t * (qz : Qbar) = (x : Qbar) * (-v * (qx : Qbar)) by linear_combination v * heulK,
        show s * (z : Qbar) + t * (qy : Qbar) = (x : Qbar) * (u * (qx : Qbar)) by linear_combination -u * heulK,
        qfPoly_homog, ← qx_mul_H_tan]; ring
    have hexp := htan_eval s t; rw [hQ_eval s t, hQeq] at hexp
    have hf1 : (q1.y : Qbar) * u + (q1.z : Qbar) * v = c1 * (s - r1 * t) := by rw [h1y', h1z']; dsimp [s, t]; ring
    have hf2 : (q2.y : Qbar) * u + (q2.z : Qbar) * v = c2 * (s - r2 * t) := by rw [h2y', h2z']; dsimp [s, t]; ring
    rw [hf1, hf2]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 (iO13_ne hx0)) (iO13_ne hqx0))
    rw [← mul_assoc, hexp]
    have hfx := iO13_ne hx0; have hfqx := iO13_ne hqx0
    dsimp only [μ, t]; field_simp [hfx, hfqx, hc1, hc2]
  have hgrad_min1 : minVal3_13 qx qy qz = 1 := (minVal3_13_eq_one_iff qx qy qz).mpr (grad_smooth_at_13_of_rat P p)
  have hγ_step : ∀ {R0 : QfPoint Qbar} (q0 : PrimPt13 R0) (r0 c0 : Qbar),
      (q0.x : Qbar) = c0 * (r0 * (x : Qbar)) → (q0.y : Qbar) = c0 * (r0 * (y : Qbar) - (qz : Qbar)) →
      (q0.z : Qbar) = c0 * (r0 * (z : Qbar) + (qy : Qbar)) →
      ∃ γ : Qbar, γ = -(x : Qbar) * c0 ∧ ptInter13 PK R0 = v13 γ := fun {R0} q0 r0 c0 h0x h0y h0z => by
    let γ : Qbar := -(x : Qbar) * c0
    refine ⟨γ, rfl, ?_⟩
    rw [ptInter13_eq_of_primPt13 p q0, ← gaussV13_lin3]
    have h1 : ((p.y * q0.z - p.z * q0.y : O13) : Qbar) = γ * (qx : Qbar) := by
      simp only [coe_sub13, coe_mul13]; rw [h0y, h0z]; dsimp only [γ]; linear_combination c0 * heulK
    have h2 : ((p.z * q0.x - p.x * q0.z : O13) : Qbar) = γ * (qy : Qbar) := by
      simp only [coe_sub13, coe_mul13]; rw [h0x, h0z]; dsimp only [γ]; ring
    have h3 : ((p.x * q0.y - p.y * q0.x : O13) : Qbar) = γ * (qz : Qbar) := by
      simp only [coe_sub13, coe_mul13]; rw [h0x, h0y]; dsimp only [γ]; ring
    have heq : C ((p.y * q0.z - p.z * q0.y : O13) : Qbar) * X (0 : Fin 3) +
        C ((p.z * q0.x - p.x * q0.z : O13) : Qbar) * X 1 + C ((p.x * q0.y - p.y * q0.x : O13) : Qbar) * X 2 =
        C γ * (C (qx : Qbar) * X 0 + C (qy : Qbar) * X 1 + C (qz : Qbar) * X 2) := by
      rw [h1, h2, h3]; simp only [map_mul]; ring
    rw [heq, gaussV13_C_mul, gaussV13_lin3, hgrad_min1, mul_one]
  obtain ⟨γ1, hγ1_eq, hI1⟩ := hγ_step q1 r1 c1 h1x' h1y' h1z'
  obtain ⟨γ2, hγ2_eq, hI2⟩ := hγ_step q2 r2 c2 h2x' h2y' h2z'
  have hprod_eq : μ * γ1 * γ2 * (qx : Qbar) = -(H : Qbar) := by
    rw [hγ1_eq, hγ2_eq]; dsimp only [μ]; have hfx := iO13_ne hx0; have hfqx := iO13_ne hqx0; field_simp [hfx, hfqx, hc1, hc2]
  have hval_prod : v13 μ * ptInter13 PK Q1 * ptInter13 PK Q2 * v13 (qx : Qbar) = v13 (H : Qbar) := by
    have := congrArg v13 hprod_eq
    conv_rhs at this => rw [Valuation.map_neg]
    rw [map_mul, map_mul, map_mul, ← hI1, ← hI2] at this; exact this
  have hHK_1 : gaussV13 HK = 1 := gaussV13_H_tan_eq_one_of_rat P p
  have hgauss_RHS : 1 = v13 μ * (ptInter13 (P0_pt Qbar) PK) ^ 2 * ptInter13 (P0_pt Qbar) Q1 * ptInter13 (P0_pt Qbar) Q2 := by
    have h1 := congrArg gaussV13 hpolyK
    rw [hHK_1, gaussV13_C_mul] at h1
    dsimp only [RHS0, linY] at h1
    rw [gaussV13_mul, gaussV13_mul, sq, gaussV13_mul, gaussV13_lin2, gaussV13_lin2, gaussV13_lin2,
      ← ptInter13_P0_eq p, ← ptInter13_P0_eq q1, ← ptInter13_P0_eq q2] at h1
    simpa [sq, mul_assoc] using h1
  rw [hT_eq, pairS13_add (by rw [notMem_support_iff]; exact single_eq_of_ne (fun h => hQ1_ne_PK (ptPlace_injective Qbar h).symm))
      (by rw [notMem_support_iff]; exact single_eq_of_ne (fun h => hQ2_ne_PK (ptPlace_injective Qbar h).symm)),
    pairS13_add (by rw [notMem_support_iff]; exact single_eq_of_ne (fun h => hQ1_ne_P0 (ptPlace_injective Qbar h).symm))
      (by rw [notMem_support_iff]; exact single_eq_of_ne (fun h => hQ2_ne_P0 (ptPlace_injective Qbar h).symm)),
    pairS13_single_one, pairS13_single_one, pairS13_single_one, pairS13_single_one, ptInter13_symm PK (P0_pt Qbar)]
  have hne_d1 : ptInter13 (P0_pt Qbar) Q1 ≠ 0 := (ptInter13_ne_zero_iff _ _).mpr hQ1_ne_P0.symm
  have hne_d2 : ptInter13 (P0_pt Qbar) Q2 ≠ 0 := (ptInter13_ne_zero_iff _ _).mpr hQ2_ne_P0.symm
  have hne_qx : v13 (qx : Qbar) ≠ 0 := (Valuation.ne_zero_iff v13).mpr (iO13_ne hqx0)
  have hne_μ : v13 μ ≠ 0 := (Valuation.ne_zero_iff v13).mpr (neg_ne_zero.mpr (div_ne_zero (iO13_ne hH0)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (iO13_ne hx0)) (iO13_ne hqx0)) hc1) hc2)))
  have hmul_eq : (ptInter13 PK Q1 * ptInter13 PK Q2) * v13 (qx : Qbar) =
      v13 (H : Qbar) * (ptInter13 (P0_pt Qbar) PK) ^ 2 * (ptInter13 (P0_pt Qbar) Q1 * ptInter13 (P0_pt Qbar) Q2) := by
    apply mul_left_cancel₀ hne_μ
    calc v13 μ * ((ptInter13 PK Q1 * ptInter13 PK Q2) * v13 (qx : Qbar))
        = (v13 μ * ptInter13 PK Q1 * ptInter13 PK Q2 * v13 (qx : Qbar)) * 1 := by rw [mul_one]; ac_rfl
      _ = v13 (H : Qbar) * (v13 μ * (ptInter13 (P0_pt Qbar) PK) ^ 2 * ptInter13 (P0_pt Qbar) Q1 * ptInter13 (P0_pt Qbar) Q2) := by
          rw [hval_prod, ← hgauss_RHS]
      _ = v13 μ * (v13 (H : Qbar) * (ptInter13 (P0_pt Qbar) PK) ^ 2 * (ptInter13 (P0_pt Qbar) Q1 * ptInter13 (P0_pt Qbar) Q2)) := by ac_rfl
  rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hne_d1 hne_d2) hne_qx]
  exact hmul_eq.trans (by ac_rfl)

private lemma gaussV13_evalV_family {P : QfPoint ℚ} (p : PrimPt13 (mapPt ιQbar P))
    {d : ℕ} {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    (Ffam : ι → V d ℤ) (fix : Stage2.Div ℚ) (hfix_nn : 0 ≤ fix) (hnotP : ptPlace P ∉ fix.support)
    (hfix_le : ∀ i (hQ : mapV d aZQ (Ffam i) ≠ 0), fix ≤ divHom d (mapV d aZQ (Ffam i)) hQ)
    (i0 : ι) (hFk : mapV d (Int.castRingHom k13) (Ffam i0) ≠ 0) (hFQ : mapV d aZQ (Ffam i0) ≠ 0)
    (hnot_res : redPt13 (mapPt ιQbar P) ∉ redPts13 (divHom d (mapV d aZQ (Ffam i0)) hFQ - fix))
    (e : ι → (σ →₀ ℕ)) (he : Function.Injective e) :
    evalV d (mapV d iZO13 (Ffam i0)) p.x p.y p.z ≠ 0 ∧
    gaussV13 (∑ i : ι, monomial (e i) ((evalV d (mapV d iZO13 (Ffam i)) p.x p.y p.z : O13) : Qbar)) =
      pairS13 (mapPt ιQbar P) (mapDiv ιQbar fix) := by
  let PK := mapPt ιQbar P
  have hP_sm : redPt13 PK ≠ S13_pt := ratPt_redPt13_ne_S13_pt P
  have hF0_bar : mapV d ψ13 (mapV d iZO13 (Ffam i0)) ≠ 0 := by
    have hcomp : ψ13.comp iZO13 = Int.castRingHom k13 := Subsingleton.elim _ _
    rwa [show mapV d ψ13 (mapV d iZO13 (Ffam i0)) = mapV d (ψ13.comp iZO13) (Ffam i0) from rfl, hcomp]
  have hF0_eq : mapV d iO13 (mapV d iZO13 (Ffam i0)) = mapV d ιQbar (mapV d aZQ (Ffam i0)) := by
    ext m; simp [mapV, iO13, iZO13, ιQbar]
  have hF0K : mapV d iO13 (mapV d iZO13 (Ffam i0)) ≠ 0 := by
    rw [hF0_eq]; exact fun h0 => hFQ (by ext m; exact ιQbar.injective ((congrFun h0 m).trans (map_zero _).symm))
  have hdiv0K : divHom d (mapV d iO13 (mapV d iZO13 (Ffam i0))) hF0K = mapDiv ιQbar (divHom d (mapV d aZQ (Ffam i0)) hFQ) := by
    rw [mapDiv_divHom]; exact dHc13 hF0K _ hF0_eq
  have hF0p_ne : evalV d (mapV d iZO13 (Ffam i0)) p.x p.y p.z ≠ 0 := fun h0 => by
    have hposK : 0 < divHom d (mapV d iO13 (mapV d iZO13 (Ffam i0))) hF0K (ptPlace PK) := by
      dsimp only [PK]; rw [p.hP]
      exact (divHom_ptPlace_pos_iff d _ hF0K _ _ _ p.hneK p.hQK).mpr (by rw [mapV_evalV_O13, h0]; rfl)
    rw [hdiv0K, mapDiv_ptPlace_apply_self] at hposK
    have hmem_res : ptPlace PK ∈ (mapDiv ιQbar (divHom d (mapV d aZQ (Ffam i0)) hFQ - fix)).support := by
      rw [mem_support_iff, mapDiv_ptPlace_apply_self, Finsupp.sub_apply, notMem_support_iff.mp hnotP, sub_zero]; omega
    exact hnot_res (by simpa [ptOfPlaceQbar_ptPlace] using mem_redPts13_of_support hmem_res)
  have hnot_PK_fix : ptPlace PK ∉ (mapDiv ιQbar fix).support := by
    rw [notMem_support_iff, mapDiv_ptPlace_apply_self]; exact notMem_support_iff.mp hnotP
  have hnot_PK_res : ptPlace PK ∉ (mapDiv ιQbar (divHom d (mapV d aZQ (Ffam i0)) hFQ - fix)).support := fun hm =>
    hnot_res (by simpa [ptOfPlaceQbar_ptPlace] using mem_redPts13_of_support hm)
  have hval0 : v13 ((evalV d (mapV d iZO13 (Ffam i0)) p.x p.y p.z : O13) : Qbar) = pairS13 PK (mapDiv ιQbar fix) := by
    rw [v13_evalV_eq_pairS13 hF0_bar hF0K hP_sm p hF0p_ne, hdiv0K]
    set Res := divHom d (mapV d aZQ (Ffam i0)) hFQ - fix
    have hF_split : mapDiv ιQbar (divHom d (mapV d aZQ (Ffam i0)) hFQ) = mapDiv ιQbar fix + mapDiv ιQbar Res := by
      rw [show divHom d (mapV d aZQ (Ffam i0)) hFQ = fix + Res by dsimp [Res]; abel, map_add]
    rw [hF_split, pairS13_add hnot_PK_fix hnot_PK_res, pairS13_mapDiv_eq_one_of_notMem_redPts13 hnot_res, mul_one]
  refine ⟨hF0p_ne, ?_⟩
  rw [gaussV13_sum_monomial e he]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    by_cases hi0 : evalV d (mapV d iZO13 (Ffam i)) p.x p.y p.z = 0
    · rw [hi0, coe_zero13, map_zero]; exact zero_le
    · have hiQ : mapV d aZQ (Ffam i) ≠ 0 := fun h0 => hi0 (Subtype.ext (by
        have h1 : mapV d iO13 (mapV d iZO13 (Ffam i)) = 0 := by
          ext m; have := congrFun h0 m; simp [mapV, iO13, iZO13]; exact_mod_cast (by simpa [mapV] using this : (Ffam i m : ℚ) = 0)
        rw [← mapV_evalV_O13, h1, evalV_zero]; rfl))
      have hi_eq : mapV d iO13 (mapV d iZO13 (Ffam i)) = mapV d ιQbar (mapV d aZQ (Ffam i)) := by
        ext m; simp [mapV, iO13, iZO13, ιQbar]
      have hiK : mapV d iO13 (mapV d iZO13 (Ffam i)) ≠ 0 := by
        rw [hi_eq]; exact fun h0 => hiQ (by ext m; exact ιQbar.injective ((congrFun h0 m).trans (map_zero _).symm))
      have hdiv_i : divHom d (mapV d iO13 (mapV d iZO13 (Ffam i))) hiK = mapDiv ιQbar (divHom d (mapV d aZQ (Ffam i)) hiQ) := by
        rw [mapDiv_divHom]; exact dHc13 hiK _ hi_eq
      have hle_div : mapDiv ιQbar fix ≤ divHom d (mapV d iO13 (mapV d iZO13 (Ffam i))) hiK := by
        rw [hdiv_i]; exact sub_nonneg.mp (by rw [← map_sub]; exact mapDiv_nonneg ιQbar (sub_nonneg.mpr (hfix_le i hiQ)))
      have hnot_i : ptPlace PK ∉ (divHom d (mapV d iO13 (mapV d iZO13 (Ffam i))) hiK).support := fun hm =>
        hi0 (Subtype.ext (by have hz := evalVZero_of_ptPlace_mem_divHom hiK hm; dsimp only [PK] at hz; rwa [p.hP, evalVZero_mkPt, mapV_evalV_O13] at hz))
      exact le_trans (v13_evalV_le_pairS13 hiK hP_sm p hi0) (pairS13_anti hle_div hnot_i (mapDiv_nonneg ιQbar hfix_nn))
  · rw [← hval0]; exact Finset.le_sup (f := fun i => v13 ((evalV d (mapV d iZO13 (Ffam i)) p.x p.y p.z : O13) : Qbar)) (Finset.mem_univ i0)

private noncomputable def toExp3_13 (t : ℕ × ℕ × ℕ) : Fin 3 →₀ ℕ := single 0 t.1 + single 1 t.2.1 + single 2 t.2.2
private lemma toExp3_13_inj : Function.Injective toExp3_13 := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
  have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
  have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
  have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
  simp [toExp3_13] at h0 h1 h2; exact Prod.ext h0 (Prod.ext h1 h2)
private lemma monomial_toExp3_13 (a b c : ℕ) (r : Qbar) :
    monomial (toExp3_13 (a, b, c)) r = X (0 : Fin 3) ^ a * X 1 ^ b * X 2 ^ c * C r := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial]; simp [toExp3_13]
private def e3Tup13 : Fin 10 → ℕ × ℕ × ℕ :=
  ![(3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1), (1, 0, 2), (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3)]
private def e4Tup13 : Fin 15 → ℕ × ℕ × ℕ :=
  ![(4, 0, 0), (3, 1, 0), (3, 0, 1), (2, 2, 0), (2, 1, 1), (2, 0, 2), (1, 3, 0), (1, 2, 1), (1, 1, 2), (1, 0, 3), (0, 4, 0), (0, 3, 1), (0, 2, 2), (0, 1, 3), (0, 0, 4)]
private lemma e3_13_inj : Function.Injective (fun m => toExp3_13 (e3Tup13 m)) := toExp3_13_inj.comp (by decide : Function.Injective e3Tup13)
private lemma e4_13_inj : Function.Injective (fun m => toExp3_13 (e4Tup13 m)) := toExp3_13_inj.comp (by decide : Function.Injective e4Tup13)
private noncomputable def e2Pow13 (n : ℕ) (k : Fin (n + 1)) : Fin 2 →₀ ℕ := single 0 k.1 + single 1 (n - k.1)
private lemma e2Pow13_inj (n : ℕ) : Function.Injective (e2Pow13 n) := fun _ _ h => Fin.ext (by
  have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simpa [e2Pow13] using this)
private lemma monomial_e2Pow13 (n : ℕ) (k : Fin (n + 1)) (r : Qbar) :
    monomial (e2Pow13 n k) r = X (0 : Fin 2) ^ k.1 * X 1 ^ (n - k.1) * C r := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]; simp [e2Pow13]

private lemma evalDiv_sum_single_lin13 {n : ℕ} (u : (QfFuncField Qbar)ˣ) (Qs : Fin n → QfPoint Qbar)
    (hord0 : ∀ i : Fin n, ordAt (ptPlace (Qs i)) u = 0) :
    evalDiv u (∑ i : Fin n, single (ptPlace (Qs i)) (1 : ℤ)) = ∏ i : Fin n, normRes (ptPlace (Qs i)) u.val := by
  have hgen : ∀ s : Finset (Fin n), evalDiv u (∑ i ∈ s, single (ptPlace (Qs i)) (1 : ℤ)) =
      ∏ i ∈ s, normRes (ptPlace (Qs i)) u.val := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [evalDiv]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj,
        evalDiv_add u (fun v hv => by rw [Finset.mem_singleton.mp (support_single_subset hv)]; exact hord0 j)
          (fun v hv => by rcases ex_of_mem_supp_sum_single hv with ⟨i, _, rfl⟩; exact hord0 i), ih]
      congr 1; rw [evalDiv, Finset.prod_subset support_single_subset (fun v _ hv => by rw [notMem_support_iff.mp hv, zpow_zero]),
        Finset.prod_singleton, single_eq_same, zpow_one]
  exact hgen Finset.univ

private lemma pairS13_sub_of_chow_families {P : QfPoint ℚ} (p : PrimPt13 (mapPt ιQbar P))
    {D : Stage2.Div ℚ} (hD_nn : 0 ≤ D) {n : ℕ} (hn_pos : 0 < n) (hD_deg : degDiv D = n)
    (D_K : Qbar) (hDK : D_K ≠ 0) (H : MvPolynomial (Fin 3) Qbar)
    (hdisj111 : Disjoint (divHom 1 (linFormV1 (1 : Qbar) 1 1) linFormV1_111_ne_zero).support (mapDiv ιQbar D).support)
    (hchowL : ∀ (a b c : Qbar) (hL : linFormV1 a b c ≠ 0),
      Disjoint (divHom 1 (linFormV1 a b c) hL).support (mapDiv ιQbar D).support →
      evalDiv (toFuncFieldUnit 1 (linFormV1 a b c) hL /
        toFuncFieldUnit 1 (linFormV1 (1 : Qbar) 1 1) linFormV1_111_ne_zero) (mapDiv ιQbar D) =
        MvPolynomial.eval ![a, b, c] H / D_K)
    {d1 d2 : ℕ} {ι1 ι2 : Type} [Fintype ι1] [DecidableEq ι1] [Fintype ι2] [DecidableEq ι2]
    (F1 : ι1 → V d1 ℤ) (fix1 : Stage2.Div ℚ) (hfix1_nn : 0 ≤ fix1) (hnotP1 : ptPlace P ∉ fix1.support)
    (hfix1_le : ∀ i (hQ : mapV d1 aZQ (F1 i) ≠ 0), fix1 ≤ divHom d1 (mapV d1 aZQ (F1 i)) hQ)
    (i1 : ι1) (hFk1 : mapV d1 (Int.castRingHom k13) (F1 i1) ≠ 0) (hFQ1 : mapV d1 aZQ (F1 i1) ≠ 0)
    (hnot_res1 : redPt13 (mapPt ιQbar P) ∉ redPts13 (divHom d1 (mapV d1 aZQ (F1 i1)) hFQ1 - fix1))
    (e1 : ι1 → (Fin 3 →₀ ℕ)) (he1 : Function.Injective e1)
    (hH1 : aeval ![C (p.z : Qbar) * X (1 : Fin 3) - C (p.y : Qbar) * X 2,
        -C (p.z : Qbar) * X 0 + C (p.x : Qbar) * X 2,
        C (p.y : Qbar) * X 0 - C (p.x : Qbar) * X 1] H =
      ∑ i : ι1, monomial (e1 i) ((evalV d1 (mapV d1 iZO13 (F1 i)) p.x p.y p.z : O13) : Qbar))
    (F2 : ι2 → V d2 ℤ) (fix2 : Stage2.Div ℚ) (hfix2_nn : 0 ≤ fix2) (hnotP2 : ptPlace P ∉ fix2.support)
    (hfix2_le : ∀ i (hQ : mapV d2 aZQ (F2 i) ≠ 0), fix2 ≤ divHom d2 (mapV d2 aZQ (F2 i)) hQ)
    (i2 : ι2) (hFk2 : mapV d2 (Int.castRingHom k13) (F2 i2) ≠ 0) (hFQ2 : mapV d2 aZQ (F2 i2) ≠ 0)
    (hnot_res2 : redPt13 (mapPt ιQbar P) ∉ redPts13 (divHom d2 (mapV d2 aZQ (F2 i2)) hFQ2 - fix2))
    (e2 : ι2 → (Fin 2 →₀ ℕ)) (he2 : Function.Injective e2)
    (hH2 : aeval ![0, X (0 : Fin 2), X 1] H =
      ∑ i : ι2, monomial (e2 i) ((evalV d2 (mapV d2 iZO13 (F2 i)) p.x p.y p.z : O13) : Qbar)) :
    ptPlace (mapPt ιQbar P) ∉ (mapDiv ιQbar D).support ∧
    ptPlace (P0_pt Qbar) ∉ (mapDiv ιQbar D).support ∧
    pairS13 (mapPt ιQbar P) (mapDiv ιQbar D) / pairS13 (P0_pt Qbar) (mapDiv ιQbar D) =
      pairS13 (mapPt ιQbar P) (mapDiv ιQbar (fix1 - fix2)) := by
  let PK := mapPt ιQbar P
  obtain ⟨Qs0, hQs0⟩ := effDiv_eq_sum_fin_of_split (mapDiv_nonneg ιQbar hD_nn) (fun v _ => Stage3.exists_ptPlace_of_isAlgClosed v)
  have hdegn : (degDiv (mapDiv ιQbar D)).toNat = n := by rw [degDiv_mapDiv, hD_deg]; exact Int.toNat_natCast n
  let Qs : Fin n → QfPoint Qbar := fun i => Qs0 (i.cast hdegn.symm)
  have hD_sum : mapDiv ιQbar D = ∑ i : Fin n, single (ptPlace (Qs i)) (1 : ℤ) := by
    rw [hQs0]; exact (Fintype.sum_equiv (finCongr hdegn.symm) _ _ fun _ => rfl).symm
  let qs : (i : Fin n) → PrimPt13 (Qs i) := fun i => Classical.choice (exists_primPt13 (Qs i))
  let xQ : Fin n → Qbar := fun i => (qs i).x; let yQ : Fin n → Qbar := fun i => (qs i).y; let zQ : Fin n → Qbar := fun i => (qs i).z
  have h111 : ∀ i : Fin n, xQ i + yQ i + zQ i ≠ 0 := fun i h0 =>
    Finset.disjoint_left.mp hdisj111 (by
      rw [(qs i).hP]; exact ptPlace_mem_support_divHom_of_evalV_zero linFormV1_111_ne_zero
        (by rw [evalV_linFormV1 _ _ _ _ _ _ (qs i).hQK]; simpa [xQ, yQ, zQ] using h0))
      (hD_sum ▸ mem_supp_sum_single Qs i)
  have hchow_poly : C D_K * (∏ i : Fin n, (X 0 * C (xQ i) + X 1 * C (yQ i) + X 2 * C (zQ i))) =
      C (∏ i : Fin n, (xQ i + yQ i + zQ i)) * H := by
    refine chow_poly_eq_of_eval xQ yQ zQ (fun i => (qs i).hneK) h111 D_K hDK H fun a b c hall => ?_
    have habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      have hne := hall ⟨0, hn_pos⟩; by_contra h0; push Not at h0; exact hne (by simp [h0.1, h0.2.1, h0.2.2])
    have hL_ne : linFormV1 a b c ≠ 0 := lin_ne_zero_of_coords habc
    have hdisjL : Disjoint (divHom 1 (linFormV1 a b c) hL_ne).support (mapDiv ιQbar D).support := by
      rw [hD_sum]; refine Finset.disjoint_right.mpr fun v hv => ?_
      rcases ex_of_mem_supp_sum_single hv with ⟨i, _, rfl⟩
      rw [notMem_support_iff, (qs i).hP]
      refine le_antisymm (not_lt.mp fun hpos => hall i ?_) (divHom_nonneg 1 _ hL_ne _)
      have hev := (divHom_ptPlace_pos_iff 1 _ hL_ne _ _ _ (qs i).hneK (qs i).hQK).mp hpos
      rwa [evalV_linFormV1 _ _ _ _ _ _ (qs i).hQK] at hev
    rw [← hchowL a b c hL_ne hdisjL, hD_sum]
    let u := toFuncFieldUnit 1 (linFormV1 a b c) hL_ne / toFuncFieldUnit 1 (linFormV1 (1 : Qbar) 1 1) linFormV1_111_ne_zero
    rw [evalDiv_sum_single_lin13 u Qs (fun i => ordAt_div_zero_of_disj hL_ne linFormV1_111_ne_zero hdisjL hdisj111 (hD_sum ▸ mem_supp_sum_single Qs i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(qs i).hP]; dsimp only [u]; rw [Units.val_div_eq_div_val]
    change _ = normRes _ (toFuncField 1 _ / toFuncField 1 _)
    rw [normRes_ptPlace_divHomRatio _ _ (qs i).hneK (qs i).hQK (by rw [evalV_linFormV1 _ _ _ _ _ _ (qs i).hQK]; simpa [xQ, yQ, zQ] using h111 i),
      evalV_linFormV1 _ _ _ _ _ _ (qs i).hQK, evalV_linFormV1 _ _ _ _ _ _ (qs i).hQK]; simp [xQ, yQ, zQ]
  obtain ⟨hi1, hg1⟩ := gaussV13_evalV_family p F1 fix1 hfix1_nn hnotP1 hfix1_le i1 hFk1 hFQ1 hnot_res1 e1 he1
  obtain ⟨hi2, hg2⟩ := gaussV13_evalV_family p F2 fix2 hfix2_nn hnotP2 hfix2_le i2 hFk2 hFQ2 hnot_res2 e2 he2
  have hprod111_ne : (∏ i : Fin n, (xQ i + yQ i + zQ i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h111 i
  have hsum_ne : ∀ {σ ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → (σ →₀ ℕ)) (he : Function.Injective e)
      (v : ι → Qbar) (j0 : ι), v j0 ≠ 0 → (∑ m : ι, monomial (e m) (v m)) ≠ 0 := fun e he v j0 hj0 h0 => hj0 (by
    have hc := congrArg (fun P => P.coeff (e j0)) h0
    rw [coeff_sum, Finset.sum_eq_single j0 (fun j _ hji => by simp [coeff_monomial, he.ne hji]) (fun h => absurd (Finset.mem_univ _) h)] at hc
    simpa [coeff_monomial] using hc)
  have hsub1 : C D_K * (∏ i : Fin n, (C ((p.y * (qs i).z - p.z * (qs i).y : O13) : Qbar) * X (0 : Fin 3) +
        C ((p.z * (qs i).x - p.x * (qs i).z : O13) : Qbar) * X 1 +
        C ((p.x * (qs i).y - p.y * (qs i).x : O13) : Qbar) * X 2)) =
      C (∏ i : Fin n, (xQ i + yQ i + zQ i)) * ∑ m : ι1, monomial (e1 m) ((evalV d1 (mapV d1 iZO13 (F1 m)) p.x p.y p.z : O13) : Qbar) := by
    let φ1 : MvPolynomial (Fin 3) Qbar →ₐ[Qbar] MvPolynomial (Fin 3) Qbar :=
      aeval ![C (p.z : Qbar) * X (1 : Fin 3) - C (p.y : Qbar) * X 2,
        -C (p.z : Qbar) * X 0 + C (p.x : Qbar) * X 2, C (p.y : Qbar) * X 0 - C (p.x : Qbar) * X 1]
    have h := congrArg φ1 hchow_poly; rw [map_mul, map_mul, aeval_C, aeval_C, algebraMap_eq] at h
    dsimp only [φ1] at h; rw [hH1] at h; rw [← h]; congr 1
    rw [map_prod]; refine Finset.prod_congr rfl fun i _ => ?_
    simp only [map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, xQ, yQ, zQ, coe_sub13, coe_mul13, map_sub]
    ring
  have hsum1_ne := hsum_ne e1 he1 (fun m => ((evalV d1 (mapV d1 iZO13 (F1 m)) p.x p.y p.z : O13) : Qbar)) i1 (iO13_ne hi1)
  have hQ_ne_PK : ∀ i : Fin n, PK ≠ Qs i := fun i heq => by
    obtain ⟨u, hux, huy, huz⟩ := primPt13_unit_scale (P := PK) p (heq.symm ▸ qs i)
    have hcast : ∀ {A B : QfPoint Qbar} (h : A = B) (q' : PrimPt13 B),
        (h.symm ▸ q' : PrimPt13 A).x = q'.x ∧ (h.symm ▸ q' : PrimPt13 A).y = q'.y ∧ (h.symm ▸ q' : PrimPt13 A).z = q'.z := by
      rintro _ _ rfl _; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hx', hy', hz'⟩ := hcast heq (qs i); rw [hx'] at hux; rw [hy'] at huy; rw [hz'] at huz
    have hLHS0 : C D_K * (∏ j : Fin n, (C ((p.y * (qs j).z - p.z * (qs j).y : O13) : Qbar) * X (0 : Fin 3) +
        C ((p.z * (qs j).x - p.x * (qs j).z : O13) : Qbar) * X 1 +
        C ((p.x * (qs j).y - p.y * (qs j).x : O13) : Qbar) * X 2)) = 0 := by
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [hux, huy, huz]; simp [show u.1 * (qs i).y * (qs i).z - u.1 * (qs i).z * (qs i).y = 0 by ring,
          show u.1 * (qs i).z * (qs i).x - u.1 * (qs i).x * (qs i).z = 0 by ring,
          show u.1 * (qs i).x * (qs i).y - u.1 * (qs i).y * (qs i).x = 0 by ring]), mul_zero]
    rw [hsub1] at hLHS0; exact mul_ne_zero (C_ne_zero.mpr hprod111_ne) hsum1_ne hLHS0
  have hsub2 : C D_K * (∏ i : Fin n, (C ((qs i).y : Qbar) * X (0 : Fin 2) + C ((qs i).z : Qbar) * X 1)) =
      C (∏ i : Fin n, (xQ i + yQ i + zQ i)) * ∑ m : ι2, monomial (e2 m) ((evalV d2 (mapV d2 iZO13 (F2 m)) p.x p.y p.z : O13) : Qbar) := by
    let φ2 : MvPolynomial (Fin 3) Qbar →ₐ[Qbar] MvPolynomial (Fin 2) Qbar := aeval ![0, X (0 : Fin 2), X 1]
    have h := congrArg φ2 hchow_poly; rw [map_mul, map_mul, aeval_C, aeval_C, algebraMap_eq] at h
    dsimp only [φ2] at h; rw [hH2] at h; rw [← h]; congr 1
    rw [map_prod]; refine Finset.prod_congr rfl fun i _ => ?_
    simp only [map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, yQ, zQ]; ring
  have hsum2_ne := hsum_ne e2 he2 (fun m => ((evalV d2 (mapV d2 iZO13 (F2 m)) p.x p.y p.z : O13) : Qbar)) i2 (iO13_ne hi2)
  have hQ_ne_P0 : ∀ i : Fin n, Qs i ≠ P0_pt Qbar := fun i heq => by
    rw [(qs i).hP] at heq; rcases mkPt_eq_iff.mp heq with ⟨_, _, _, hy, hz⟩; simp only [mul_zero] at hy hz
    have hLHS0 : C D_K * (∏ j : Fin n, (C ((qs j).y : Qbar) * X (0 : Fin 2) + C ((qs j).z : Qbar) * X 1)) = 0 := by
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hy, hz]), mul_zero]
    rw [hsub2] at hLHS0; exact mul_ne_zero (C_ne_zero.mpr hprod111_ne) hsum2_ne hLHS0
  refine ⟨by rw [hD_sum, notMem_support_iff, finsupp_sum_apply]; exact Finset.sum_eq_zero fun i _ => single_eq_of_ne (fun h => hQ_ne_PK i (ptPlace_injective Qbar h)),
    by rw [hD_sum, notMem_support_iff, finsupp_sum_apply]; exact Finset.sum_eq_zero fun i _ => single_eq_of_ne (fun h => hQ_ne_P0 i (ptPlace_injective Qbar h).symm), ?_⟩
  have hm1 := congrArg gaussV13 hsub1
  rw [gaussV13_C_mul, gaussV13_prod, gaussV13_C_mul, hg1] at hm1
  have hm2 := congrArg gaussV13 hsub2
  rw [gaussV13_C_mul, gaussV13_prod, gaussV13_C_mul, hg2] at hm2
  have hps : ∀ (A : QfPoint Qbar) (hA : ∀ i : Fin n, A ≠ Qs i) (s : Finset (Fin n)),
      pairS13 A (∑ i ∈ s, single (ptPlace (Qs i)) (1 : ℤ)) = ∏ i ∈ s, ptInter13 A (Qs i) := fun A hA s => by
    induction s using Finset.induction_on with
    | empty => simp [pairS13_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha,
        pairS13_add (by rw [notMem_support_iff]; exact single_eq_of_ne (fun h => hA a (ptPlace_injective Qbar h)))
          (by rw [notMem_support_iff, finsupp_sum_apply]; exact Finset.sum_eq_zero fun i _ => single_eq_of_ne (fun h => hA i (ptPlace_injective Qbar h))),
        pairS13_single_one, ih]
  have hS1 : (∏ i : Fin n, gaussV13 (C ((p.y * (qs i).z - p.z * (qs i).y : O13) : Qbar) * X (0 : Fin 3) +
        C ((p.z * (qs i).x - p.x * (qs i).z : O13) : Qbar) * X 1 +
        C ((p.x * (qs i).y - p.y * (qs i).x : O13) : Qbar) * X 2)) = pairS13 PK (mapDiv ιQbar D) := by
    rw [hD_sum, hps PK hQ_ne_PK Finset.univ]
    exact Finset.prod_congr rfl fun i _ => by rw [gaussV13_lin3, ← ptInter13_eq_of_primPt13 p (qs i)]
  have hS2 : (∏ i : Fin n, gaussV13 (C ((qs i).y : Qbar) * X (0 : Fin 2) + C ((qs i).z : Qbar) * X 1)) =
      pairS13 (P0_pt Qbar) (mapDiv ιQbar D) := by
    rw [hD_sum, hps (P0_pt Qbar) (fun i => (hQ_ne_P0 i).symm) Finset.univ]
    exact Finset.prod_congr rfl fun i _ => by rw [gaussV13_lin2, ← ptInter13_P0_eq (qs i)]
  rw [hS1] at hm1; rw [hS2] at hm2
  have hnot1 : ptPlace PK ∉ (mapDiv ιQbar fix1).support := by rw [notMem_support_iff, mapDiv_ptPlace_apply_self]; exact notMem_support_iff.mp hnotP1
  have hnot2 : ptPlace PK ∉ (mapDiv ιQbar fix2).support := by rw [notMem_support_iff, mapDiv_ptPlace_apply_self]; exact notMem_support_iff.mp hnotP2
  rw [map_sub, pairS13_sub hnot1 hnot2]
  have hne_D : v13 D_K ≠ 0 := (Valuation.ne_zero_iff v13).mpr hDK
  have hne_p111 : v13 (∏ i : Fin n, (xQ i + yQ i + zQ i)) ≠ 0 := (Valuation.ne_zero_iff v13).mpr hprod111_ne
  have hne_S2 : pairS13 (P0_pt Qbar) (mapDiv ιQbar D) ≠ 0 := pairS13_ne_zero (by
    rw [hD_sum, notMem_support_iff, finsupp_sum_apply]; exact Finset.sum_eq_zero fun i _ => single_eq_of_ne (fun h => hQ_ne_P0 i (ptPlace_injective Qbar h).symm))
  have hne_f2 : pairS13 PK (mapDiv ιQbar fix2) ≠ 0 := pairS13_ne_zero hnot2
  rw [div_eq_div_iff hne_S2 hne_f2]
  apply mul_left_cancel₀ (mul_ne_zero hne_D hne_p111)
  calc v13 D_K * v13 (∏ i : Fin n, (xQ i + yQ i + zQ i)) * (pairS13 PK (mapDiv ιQbar D) * pairS13 PK (mapDiv ιQbar fix2))
      = (v13 D_K * pairS13 PK (mapDiv ιQbar D)) * (v13 (∏ i : Fin n, (xQ i + yQ i + zQ i)) * pairS13 PK (mapDiv ιQbar fix2)) := by ac_rfl
    _ = (v13 (∏ i : Fin n, (xQ i + yQ i + zQ i)) * pairS13 PK (mapDiv ιQbar fix1)) * (v13 D_K * pairS13 (P0_pt Qbar) (mapDiv ιQbar D)) := by rw [hm1, ← hm2]
    _ = v13 D_K * v13 (∏ i : Fin n, (xQ i + yQ i + zQ i)) * (pairS13 PK (mapDiv ιQbar fix1) * pairS13 (P0_pt Qbar) (mapDiv ιQbar D)) := by ac_rfl

private lemma not_mem_fix_13 {P : QfPoint ℚ} (hNK : NotKnownRatPt P) :
    ptPlace P ∉ fixA1.support ∧ ptPlace P ∉ fixA2.support ∧ ptPlace P ∉ fixB1.support ∧ ptPlace P ∉ fixB2.support := by
  have h0 : ptPlace P ≠ Place.inf .P0 := fun h => hNK.1 (ptPlace_injective ℚ (h.trans (ptPlace_P0 ℚ).symm))
  have h2 : ptPlace P ≠ Place.inf .P2 := fun h => hNK.2.2.1 (ptPlace_injective ℚ (h.trans (ptPlace_P2 ℚ).symm))
  have h5 : ptPlace P ≠ ptPlace (P5_pt ℚ) := fun h => hNK.2.2.2.2.2.1 (ptPlace_injective ℚ h)
  have h6 : ptPlace P ≠ ptPlace (P6_pt ℚ) := fun h => hNK.2.2.2.2.2.2 (ptPlace_injective ℚ h)
  have hd : ∀ v : Place ℚ, placeDeg v ≠ 1 → ptPlace P ≠ v := fun v hv => place_ne_of_deg_ne (by rw [placeDeg_ptPlace]; exact hv.symm)
  exact ⟨by simp [fixA1, h0.symm, h5.symm, (hd V_BW2 (by rw [placeDeg_V_BW2]; decide)).symm, (hd V_S7 (by rw [placeDeg_V_S7]; decide)).symm],
    by simp [fixA2, h0.symm, (hd V_BW2 (by rw [placeDeg_V_BW2]; decide)).symm],
    by simp [fixB1, h0.symm, h2.symm, h6.symm, (hd V_BW3 (by rw [placeDeg_V_BW3]; decide)).symm,
      (hd V_S2 (by rw [placeDeg_V_S2]; decide)).symm, (hd V_S6 (by rw [placeDeg_V_S6]; decide)).symm],
    by simp [fixB2, h0.symm, (hd V_BW3 (by rw [placeDeg_V_BW3]; decide)).symm]⟩

private lemma pairS13_sub_T2Div {P : QfPoint ℚ} (hNK : NotKnownRatPt P) (p : PrimPt13 (mapPt ιQbar P)) :
    ptPlace (mapPt ιQbar P) ∉ (mapDiv ιQbar (T2Div (single (ptPlace P) 1))).support ∧
    ptPlace (P0_pt Qbar) ∉ (mapDiv ιQbar (T2Div (single (ptPlace P) 1))).support ∧
    pairS13 (mapPt ιQbar P) (mapDiv ιQbar (T2Div (single (ptPlace P) 1))) /
        pairS13 (P0_pt Qbar) (mapDiv ιQbar (T2Div (single (ptPlace P) 1))) =
      pairS13 (mapPt ιQbar P) (mapDiv ιQbar (fixA1 - fixA2)) := by
  obtain ⟨i1, hFk1, hFQ1, _, hnot1⟩ := exists_good_Phi2_13 P
  obtain ⟨i2, hFk2, hFQ2, _, hnot2⟩ := exists_good_A2_13 P
  let x : Qbar := p.x; let y : Qbar := p.y; let z : Qbar := p.z
  have hW_K : t2DenW x y z ≠ 0 := by
    rcases Quotient.exists_rep P with ⟨t, rfl⟩; rcases mkPt_eq_iff.mp p.hP with ⟨c, _, hcx, hcy, hcz⟩; intro h0
    have hsc : t2DenW (ιQbar t.x) (ιQbar t.y) (ιQbar t.z) = c ^ 4 * t2DenW x y z := by rw [hcx, hcy, hcz, t2DenW_homog]
    rw [h0, mul_zero, ← map_t2DenW] at hsc; exact t2DenW_ne_zero_rat t.hne t.hQ (ιQbar.injective (hsc.trans (map_zero _).symm))
  have hchow := evalDiv_T2Place_chowW (L := Qbar) p.hneK p.hQK hW_K
  have hT2_eq : mapDiv ιQbar (T2Div (single (ptPlace P) 1)) = T2Place (ptPlace (mkPt x y z p.hneK p.hQK)) := by
    conv_lhs => rw [T2Div_single_one, mapDiv_T2Place, p.hP]
  let H : MvPolynomial (Fin 3) Qbar := t2ChowW (X 0) (X 1 - X 0) (X 2 - X 0) (C x) (C y) (C z)
  have hH1 : aeval ![C z * X (1 : Fin 3) - C y * X 2, -C z * X 0 + C x * X 2, C y * X 0 - C x * X 1] H =
      ∑ m : Fin 10, monomial (toExp3_13 (e3Tup13 m)) ((evalV 7 (mapV 7 iZO13 (Phi2_V m)) p.x p.y p.z : O13) : Qbar) := by
    have h1 := evalV_Phi2_sum (R := MvPolynomial (Fin 3) Qbar) (x := C x) (y := C y) (z := C z) (map_qfPoly_zero C p.hQK) (X 0) (X 1) (X 2)
    have h2 : aeval ![C z * X (1 : Fin 3) - C y * X 2, -C z * X 0 + C x * X 2, C y * X 0 - C x * X 1] H =
        t2ChowW (C z * X 1 - C y * X 2) (-C z * X 0 - C z * X 1 + (C x + C y) * X 2) (C y * X 0 + (-C x - C z) * X 1 + C y * X 2) (C x) (C y) (C z) := by
      change (aeval _).toRingHom H = _; dsimp only [H]; rw [map_t2ChowW]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, aeval_X, aeval_C, algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; congr 1 <;> ring
    rw [h2, ← h1]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [show evalV 7 (mapV 7 (iZR (MvPolynomial (Fin 3) Qbar)) (Phi2_V m)) (C x) (C y) (C z) =
        C ((evalV 7 (mapV 7 iZO13 (Phi2_V m)) p.x p.y p.z : O13) : Qbar) by simp [evalV, mapV, x, y, z]]
    fin_cases m <;> simp [mon3, e3Tup13, monomial_toExp3_13, mul_assoc, mul_comm]
  have hH2 : aeval ![0, X (0 : Fin 2), X 1] H =
      ∑ k : Fin 4, monomial (e2Pow13 3 k) ((evalV 4 (mapV 4 iZO13 (A2_V k)) p.x p.y p.z : O13) : Qbar) := by
    have h1 := evalV_A2_sum (R := MvPolynomial (Fin 2) Qbar) (C x) (C y) (C z) (X 0) (X 1)
    have h2 : aeval ![0, X (0 : Fin 2), X 1] H = t2ChowW 0 (X 0) (X 1) (C x) (C y) (C z) := by
      change (aeval _).toRingHom H = _; dsimp only [H]; rw [map_t2ChowW]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, aeval_X, aeval_C, algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_zero]
    rw [h2, ← h1]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [show evalV 4 (mapV 4 (iZR (MvPolynomial (Fin 2) Qbar)) (A2_V k)) (C x) (C y) (C z) =
        C ((evalV 4 (mapV 4 iZO13 (A2_V k)) p.x p.y p.z : O13) : Qbar) by simp [evalV, mapV, x, y, z], monomial_e2Pow13]
  have hnot := not_mem_fix_13 hNK
  exact pairS13_sub_of_chow_families p (T2Div_nonneg (single_nonneg.mpr (by norm_num))) (n := 3) (by decide)
    (by rw [degDiv_T2Div, degDiv_single, placeDeg_ptPlace]; norm_num) (t2DenW x y z) hW_K H (hT2_eq.symm ▸ hchow.1)
    (fun a b c hL hd => by rw [hT2_eq, hchow.2 a b c hL (hT2_eq ▸ hd),
      show MvPolynomial.eval ![a, b, c] H = t2ChowW a (b - a) (c - a) x y z by dsimp only [H]; rw [map_t2ChowW]; simp])
    Phi2_V fixA1 fixA1_nonneg hnot.1 fixA1_le_Phi2 i1 hFk1 hFQ1 hnot1 (fun m => toExp3_13 (e3Tup13 m)) e3_13_inj hH1
    A2_V fixA2 fixA2_nonneg hnot.2.1 fixA2_le_A2 i2 hFk2 hFQ2 hnot2 (e2Pow13 3) (e2Pow13_inj 3) hH2

private lemma pairS13_sub_T3DivPt {P : QfPoint ℚ} (hNK : NotKnownRatPt P) (p : PrimPt13 (mapPt ιQbar P)) :
    ptPlace (mapPt ιQbar P) ∉ (mapDiv ιQbar (T3DivPt P)).support ∧
    ptPlace (P0_pt Qbar) ∉ (mapDiv ιQbar (T3DivPt P)).support ∧
    pairS13 (mapPt ιQbar P) (mapDiv ιQbar (T3DivPt P)) /
        pairS13 (P0_pt Qbar) (mapDiv ιQbar (T3DivPt P)) =
      pairS13 (mapPt ιQbar P) (mapDiv ιQbar (fixB1 - fixB2)) := by
  obtain ⟨i1, hFk1, hFQ1, _, hnot1⟩ := exists_good_Phi3_13 P
  obtain ⟨i2, hFk2, hFQ2, _, hnot2⟩ := exists_good_B2_13 P
  let x : Qbar := p.x; let y : Qbar := p.y; let z : Qbar := p.z
  rcases Quotient.exists_rep P with ⟨t, rfl⟩
  rcases mkPt_eq_iff.mp p.hP with ⟨c, hc, hcx, hcy, hcz⟩
  have hW_K : t3DenW x y z ≠ 0 := fun h0 => by
    have hsc : t3DenW (ιQbar t.x) (ιQbar t.y) (ιQbar t.z) = c ^ 5 * t3DenW x y z := by
      rw [hcx, hcy, hcz]; exact evalDeg5_homog _ c x y z
    rw [h0, mul_zero, ← map_t3DenW] at hsc; exact t3DenW_ne_zero_rat t.hne t.hQ (ιQbar.injective (hsc.trans (map_zero _).symm))
  have hchow0 := evalDiv_T3DivPt_chowW t.hne t.hQ
  let H : MvPolynomial (Fin 3) Qbar := t3ChowW (X 0) (X 1 - X 0) (X 2 - X 0) (C x) (C y) (C z)
  have hchowL : ∀ (a b c0 : Qbar) (hL : linFormV1 a b c0 ≠ 0),
      Disjoint (divHom 1 (linFormV1 a b c0) hL).support (mapDiv ιQbar (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ))).support →
      evalDiv (toFuncFieldUnit 1 (linFormV1 a b c0) hL /
        toFuncFieldUnit 1 (linFormV1 (1 : Qbar) 1 1) linFormV1_111_ne_zero)
        (mapDiv ιQbar (T3DivPt (mkPt t.x t.y t.z t.hne t.hQ))) =
      MvPolynomial.eval ![a, b, c0] H / t3DenW x y z := fun a b c0 hL hd => by
    rw [hchow0.2 a b c0 hL hd]
    have hnum : t3ChowW a (b - a) (c0 - a) (ιQbar t.x) (ιQbar t.y) (ιQbar t.z) =
        c ^ 5 * MvPolynomial.eval ![a, b, c0] H := by
      have hev : MvPolynomial.eval ![a, b, c0] H = t3ChowW a (b - a) (c0 - a) x y z := by
        dsimp only [H]; rw [map_t3ChowW]; simp
      rw [hev, hcx, hcy, hcz]; unfold t3ChowW; simp only [evalDeg5_homog]; ring
    have hden : t3DenW (ιQbar t.x) (ιQbar t.y) (ιQbar t.z) = c ^ 5 * t3DenW x y z := by
      rw [hcx, hcy, hcz]; exact evalDeg5_homog _ c x y z
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 5 hc)]
  have hH1 : aeval ![C z * X (1 : Fin 3) - C y * X 2, -C z * X 0 + C x * X 2, C y * X 0 - C x * X 1] H =
      ∑ m : Fin 15, monomial (toExp3_13 (e4Tup13 m)) ((evalV 9 (mapV 9 iZO13 (Phi3_V m)) p.x p.y p.z : O13) : Qbar) := by
    have h1 := evalV_Phi3_sum (R := MvPolynomial (Fin 3) Qbar) (x := C x) (y := C y) (z := C z) (map_qfPoly_zero C p.hQK) (X 0) (X 1) (X 2)
    have h2 : aeval ![C z * X (1 : Fin 3) - C y * X 2, -C z * X 0 + C x * X 2, C y * X 0 - C x * X 1] H =
        t3ChowW (C z * X 1 - C y * X 2) (-C z * X 0 - C z * X 1 + (C x + C y) * X 2) (C y * X 0 + (-C x - C z) * X 1 + C y * X 2) (C x) (C y) (C z) := by
      change (aeval _).toRingHom H = _; dsimp only [H]; rw [map_t3ChowW]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, aeval_X, aeval_C, algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; congr 1 <;> ring
    rw [h2, ← h1]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [show evalV 9 (mapV 9 (iZR (MvPolynomial (Fin 3) Qbar)) (Phi3_V m)) (C x) (C y) (C z) =
        C ((evalV 9 (mapV 9 iZO13 (Phi3_V m)) p.x p.y p.z : O13) : Qbar) by simp [evalV, mapV, x, y, z]]
    fin_cases m <;> simp [mon4, e4Tup13, monomial_toExp3_13, mul_assoc, mul_comm]
  have hH2 : aeval ![0, X (0 : Fin 2), X 1] H =
      ∑ k : Fin 5, monomial (e2Pow13 4 k) ((evalV 5 (mapV 5 iZO13 (B2_V k)) p.x p.y p.z : O13) : Qbar) := by
    have h1 := evalV_B2_sum (R := MvPolynomial (Fin 2) Qbar) (C x) (C y) (C z) (X 0) (X 1)
    have h2 : aeval ![0, X (0 : Fin 2), X 1] H = t3ChowW 0 (X 0) (X 1) (C x) (C y) (C z) := by
      change (aeval _).toRingHom H = _; dsimp only [H]; rw [map_t3ChowW]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, aeval_X, aeval_C, algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_zero]
    rw [h2, ← h1]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [show evalV 5 (mapV 5 (iZR (MvPolynomial (Fin 2) Qbar)) (B2_V k)) (C x) (C y) (C z) =
        C ((evalV 5 (mapV 5 iZO13 (B2_V k)) p.x p.y p.z : O13) : Qbar) by simp [evalV, mapV, x, y, z], monomial_e2Pow13]
  have hnot := not_mem_fix_13 hNK
  exact pairS13_sub_of_chow_families p (T3DivPt_nonneg _) (n := 4) (by decide) (by rw [degDiv_T3DivPt]; rfl)
    (t3DenW x y z) hW_K H hchow0.1 hchowL
    Phi3_V fixB1 fixB1_nonneg hnot.2.2.1 fixB1_le_Phi3 i1 hFk1 hFQ1 hnot1 (fun m => toExp3_13 (e4Tup13 m)) e4_13_inj hH1
    B2_V fixB2 fixB2_nonneg hnot.2.2.2 fixB2_le_B2 i2 hFk2 hFQ2 hnot2 (e2Pow13 4) (e2Pow13_inj 4) hH2

/-! ## Section 4: Main Theorems `inter13_Eclean1` & `inter13_Eclean2` -/

private lemma pairS13_H_Z {P : QfPoint ℚ} (p : PrimPt13 (mapPt ιQbar P)) (hz : p.z ≠ 0) :
    pairS13 (mapPt ιQbar P) (mapDiv ιQbar (H_Z ℚ)) = v13 (p.z : Qbar) := by
  have hZ_bar : mapV 1 ψ13 (linFormV1 (0 : O13) 0 1) ≠ 0 := by rw [mapV_linFormV1, map_one]; exact lin_ne_zero_of_coords (Or.inr (Or.inr one_ne_zero))
  have hZK : mapV 1 iO13 (linFormV1 (0 : O13) 0 1) ≠ 0 := by rw [mapV_linFormV1, map_one]; exact lin_ne_zero_of_coords (Or.inr (Or.inr one_ne_zero))
  have hdivZ : divHom 1 (mapV 1 iO13 (linFormV1 (0 : O13) 0 1)) hZK = mapDiv ιQbar (H_Z ℚ) := by
    rw [H_Z_eq_sum_inf_gen ℚ, map_add, map_add, map_zsmul, ← ptPlace_P0, ← ptPlace_P1, ← ptPlace_P2,
      mapDiv_ptPlace, mapDiv_ptPlace, mapDiv_ptPlace, mapPt_P0, mapPt_P1, mapPt_P2, ptPlace_P0, ptPlace_P1, ptPlace_P2]
    have hff : toFuncFieldUnit 1 (mapV 1 iO13 (linFormV1 (0 : O13) 0 1)) hZK = 1 := Units.ext (by
      change toFuncField 1 _ = 1; rw [mapV_linFormV1, map_zero, map_one, toFuncField_eq_evalV,
        show mapV 1 (algebraMap Qbar (QfFuncField Qbar)) (linFormV1 (0 : Qbar) 0 1) = linFormV1 0 0 1 by simp [mapV_linFormV1],
        evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affXK_affYK Qbar)]; ring)
    ext v; simp only [divHom, divFuncRaw_apply, hff, ordAt_one, Finsupp.add_apply, Finsupp.smul_apply, one_smul, zero_add]
    rw [H_Z_eq_sum_inf_gen Qbar]; simp only [Finsupp.add_apply, Finsupp.smul_apply, zsmul_eq_mul, Finsupp.single_apply]
  have hev : evalV 1 (linFormV1 (0 : O13) 0 1) p.x p.y p.z = p.z := by rw [evalV_linFormV1 _ _ _ _ _ _ p.hQ]; ring
  rw [← hdivZ, ← hev, v13_evalV_eq_pairS13 hZ_bar hZK (ratPt_redPt13_ne_S13_pt P) p (hev.symm ▸ hz)]

private lemma pairS13_primIntForm {P : QfPoint ℚ} (p : PrimPt13 (mapPt ιQbar P))
    {d : ℕ} (F : V d ℤ) (hFb : mapV d (Int.castRingHom k13) F ≠ 0) (hFQ : mapV d aZQ F ≠ 0)
    (hne : evalV d (mapV d iZO13 F) p.x p.y p.z ≠ 0) :
    pairS13 (mapPt ιQbar P) (mapDiv ιQbar (divHom d (mapV d aZQ F) hFQ)) =
      v13 ((evalV d (mapV d iZO13 F) p.x p.y p.z : O13) : Qbar) := by
  have hFR : mapV d iO13 (mapV d iZO13 F) = mapV d ιQbar (mapV d aZQ F) := by ext m; simp [mapV, iO13, iZO13, ιQbar]
  have hFK : mapV d iO13 (mapV d iZO13 F) ≠ 0 := by rw [hFR]; exact fun h0 => hFQ (by ext m; exact ιQbar.injective ((congrFun h0 m).trans (map_zero _).symm))
  have hF_bar : mapV d ψ13 (mapV d iZO13 F) ≠ 0 := by
    have hcomp : ψ13.comp iZO13 = Int.castRingHom k13 := Subsingleton.elim _ _
    rwa [show mapV d ψ13 (mapV d iZO13 F) = mapV d (ψ13.comp iZO13) F from rfl, hcomp]
  have hdiv : divHom d (mapV d iO13 (mapV d iZO13 F)) hFK = mapDiv ιQbar (divHom d (mapV d aZQ F) hFQ) := by
    rw [mapDiv_divHom]; exact dHc13 hFK _ hFR
  rw [← hdiv, v13_evalV_eq_pairS13 hF_bar hFK (ratPt_redPt13_ne_S13_pt P) p hne]

private lemma primPt13_nine_factors_ne_zero {P : QfPoint ℚ} (hNK : NotKnownRatPt P) (p : PrimPt13 (mapPt ιQbar P)) :
    p.z ≠ 0 ∧ p.x - p.z ≠ 0 ∧ p.x - p.y - p.z ≠ 0 ∧ F4_prim p.x p.y p.z ≠ 0 ∧ G5_prim p.x p.y p.z ≠ 0 := by
  rcases Quotient.exists_rep P with ⟨t, rfl⟩
  obtain ⟨hz, hxmz, hxmymz, _, _, _, _, hF4, hG5⟩ := nine_factors_ne_zero t.hne t.hQ hNK
  rcases mkPt_eq_iff.mp p.hP with ⟨c, _, hcx, hcy, hcz⟩
  have h0 : ∀ {a : O13}, (a : Qbar) ≠ 0 → a ≠ 0 := fun ha h => ha (by rw [h, coe_zero13])
  exact ⟨h0 fun e => hz (ιQbar.injective (by rw [hcz, e, mul_zero, map_zero])),
    h0 fun e => hxmz (ιQbar.injective (by rw [show ιQbar (t.x - t.z) = c * ((p.x - p.z : O13) : Qbar) by simp only [map_sub, hcx, hcz, coe_sub13]; ring, e, mul_zero, map_zero])),
    h0 fun e => hxmymz (ιQbar.injective (by rw [show ιQbar (t.x - t.y - t.z) = c * ((p.x - p.y - p.z : O13) : Qbar) by simp only [map_sub, hcx, hcy, hcz, coe_sub13]; ring, e, mul_zero, map_zero])),
    h0 fun e => hF4 (ιQbar.injective (by rw [show ιQbar (F4_prim t.x t.y t.z) = c ^ 4 * ((F4_prim p.x p.y p.z : O13) : Qbar) by rw [map_F4_prim, hcx, hcy, hcz, F4_prim_homog, ← coe_F4_prim13], e, mul_zero, map_zero])),
    h0 fun e => hG5 (ιQbar.injective (by rw [show ιQbar (G5_prim t.x t.y t.z) = c ^ 5 * ((G5_prim p.x p.y p.z : O13) : Qbar) by rw [map_G5_prim, hcx, hcy, hcz, G5_prim_homog, ← coe_G5_prim13], e, mul_zero, map_zero]))⟩

private lemma notMem_D0_alt_13 {P : QfPoint ℚ} (hNK : NotKnownRatPt P) :
    ptPlace P ∉ D0_alt.support ∧ ptPlace (P0_pt ℚ) ∉ D0_alt.support := by
  rcases Quotient.exists_rep P with ⟨t, rfl⟩; obtain ⟨_, _, _, hL1, _, hL0, _, _, _⟩ := nine_factors_ne_zero t.hne t.hQ hNK
  have hL1P : divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ) (ptPlace ⟦t⟧) = 0 :=
    le_antisymm (not_lt.mp fun hp => hL1 (by have := (divHom_ptPlace_pos_iff 1 _ (L1_V1_ne_zero ℚ) t.x t.y t.z t.hne t.hQ).mp hp; rw [L1_V1, evalV_linFormV1 _ _ _ _ _ _ t.hQ] at this; simpa [lineL1] using this)) (divHom_nonneg 1 _ _ _)
  have hL0P : divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ) (ptPlace ⟦t⟧) = 0 :=
    le_antisymm (not_lt.mp fun hp => hL0 (by have := (divHom_ptPlace_pos_iff 1 _ (L0_V1_ne_zero ℚ) t.x t.y t.z t.hne t.hQ).mp hp; rw [L0_V1, evalV_linFormV1 _ _ _ _ _ _ t.hQ] at this; simpa [lineL0] using this)) (divHom_nonneg 1 _ _ _)
  have hL1_0 : divHom 1 (L1_V1 ℚ) (L1_V1_ne_zero ℚ) (ptPlace (P0_pt ℚ)) = 0 :=
    le_antisymm (not_lt.mp fun hp => one_ne_zero (by have := (divHom_ptPlace_pos_iff 1 _ (L1_V1_ne_zero ℚ) 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring)).mp hp; rw [L1_V1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)] at this; linear_combination this)) (divHom_nonneg 1 _ _ _)
  have hL0_0 : divHom 1 (L0_V1 ℚ) (L0_V1_ne_zero ℚ) (ptPlace (P0_pt ℚ)) = 1 := by
    rw [ptPlace_P0]; have hQ : mapV 1 (iZR ℚ) (linFormV1 0 1 3) = L0_V1 ℚ := by
      simp [L0_V1, mapV_linFormV1, map_zero, map_one, map_ofNat]
    rw [← dHc13 (hQ.symm ▸ L0_V1_ne_zero ℚ) (L0_V1_ne_zero ℚ) hQ]; exact divHom_L0_P0_eq1 (F := ℚ) (hQ.symm ▸ L0_V1_ne_zero ℚ)
  have hne0 : ptPlace (P0_pt ℚ) ≠ ptPlace (⟦t⟧ : QfPoint ℚ) := fun h => hNK.1 (ptPlace_injective ℚ h).symm
  exact ⟨by rw [notMem_support_iff]; change D0_alt _ = 0; simp [D0_alt, hL1P, hL0P, hne0],
    by rw [notMem_support_iff]; change D0_alt _ = 0; simp [D0_alt, hL1_0, hL0_0]⟩

private lemma disj_ptDiff_Eclean1_13 {P : QfPoint ℚ} (hNK : NotKnownRatPt P)
    (hP_T2 : ptPlace P ∉ (T2Div (single (ptPlace P) 1)).support)
    (hP0_T2 : ptPlace (P0_pt ℚ) ∉ (T2Div (single (ptPlace P) 1)).support)
    (hP_T : ptPlace P ∉ (tanResDiv P).support) (hP0_T : ptPlace (P0_pt ℚ) ∉ (tanResDiv P).support) :
    Disjoint (ptDiff P (P0_pt ℚ)).1.support (Eclean1 P).1.support := by
  have hD0_not := notMem_D0_alt_13 hNK
  rw [Finset.disjoint_left]; intro v hv
  have hcases : v = ptPlace P ∨ v = ptPlace (P0_pt ℚ) := by
    by_contra h; push Not at h; exact mem_support_iff.mp hv (by simp [ptDiff, Ne.symm h.1, Ne.symm h.2])
  have h10 : ptPlace (P1_pt ℚ) ≠ ptPlace (P0_pt ℚ) := fun h => by rcases mkPt_eq_iff.mp (ptPlace_injective ℚ h) with ⟨_, _, _, hy, _⟩; simp at hy
  have h40 : ptPlace (P4_pt ℚ) ≠ ptPlace (P0_pt ℚ) := fun h => by rcases mkPt_eq_iff.mp (ptPlace_injective ℚ h) with ⟨_, _, _, hy, _⟩; simp at hy
  rcases hcases with rfl | rfl
  · have h1P : ptPlace (P1_pt ℚ) ≠ ptPlace P := fun h => hNK.2.1 (ptPlace_injective ℚ h).symm
    have h4P : ptPlace (P4_pt ℚ) ≠ ptPlace P := fun h => hNK.2.2.2.2.1 (ptPlace_injective ℚ h).symm
    simp [Eclean1, notMem_support_iff.mp hP_T2, notMem_support_iff.mp hP_T, notMem_support_iff.mp hD0_not.1, h1P, h4P]
  · simp [Eclean1, notMem_support_iff.mp hP0_T2, notMem_support_iff.mp hP0_T, notMem_support_iff.mp hD0_not.2, h10, h40]

private lemma disj_ptDiff_Eclean2_13 {P : QfPoint ℚ} (hNK : NotKnownRatPt P)
    (hP_T2 : ptPlace P ∉ (T2Div (single (ptPlace P) 1)).support)
    (hP0_T2 : ptPlace (P0_pt ℚ) ∉ (T2Div (single (ptPlace P) 1)).support)
    (hP_T3 : ptPlace P ∉ (T3DivPt P).support) (hP0_T3 : ptPlace (P0_pt ℚ) ∉ (T3DivPt P).support) :
    Disjoint (ptDiff P (P0_pt ℚ)).1.support (Eclean2 P).1.support := by
  rw [Finset.disjoint_left]; intro v hv
  have hcases : v = ptPlace P ∨ v = ptPlace (P0_pt ℚ) := by
    by_contra h; push Not at h; exact mem_support_iff.mp hv (by simp [ptDiff, Ne.symm h.1, Ne.symm h.2])
  have h10 : ptPlace (P1_pt ℚ) ≠ ptPlace (P0_pt ℚ) := fun h => by rcases mkPt_eq_iff.mp (ptPlace_injective ℚ h) with ⟨_, _, _, hy, _⟩; simp at hy
  have h20 : ptPlace (P2_pt ℚ) ≠ ptPlace (P0_pt ℚ) := fun h => by rcases mkPt_eq_iff.mp (ptPlace_injective ℚ h) with ⟨_, _, _, hy, _⟩; simp at hy
  have h40 : ptPlace (P4_pt ℚ) ≠ ptPlace (P0_pt ℚ) := fun h => by rcases mkPt_eq_iff.mp (ptPlace_injective ℚ h) with ⟨_, _, _, hy, _⟩; simp at hy
  rcases hcases with rfl | rfl
  · have h1P : ptPlace (P1_pt ℚ) ≠ ptPlace P := fun h => hNK.2.1 (ptPlace_injective ℚ h).symm
    have h2P : ptPlace (P2_pt ℚ) ≠ ptPlace P := fun h => hNK.2.2.1 (ptPlace_injective ℚ h).symm
    have h4P : ptPlace (P4_pt ℚ) ≠ ptPlace P := fun h => hNK.2.2.2.2.1 (ptPlace_injective ℚ h).symm
    simp [Eclean2, notMem_support_iff.mp hP_T3, notMem_support_iff.mp hP_T2, h1P, h2P, h4P]
  · simp [Eclean2, notMem_support_iff.mp hP0_T3, notMem_support_iff.mp hP0_T2, h10, h20, h40]

private lemma v13_psi1PrimVal_eq {P : QfPoint ℚ} (hNK : NotKnownRatPt P) (p : PrimPt13 (mapPt ιQbar P)) :
    (v13 ((F4_prim p.x p.y p.z : O13) : Qbar) ^ (3 : ℤ) * v13 ((qfDx p.x p.y p.z : O13) : Qbar) *
      v13 ((lineL0 p.x p.y p.z : O13) : Qbar) ^ (13 : ℤ)) /
    (v13 (p.z : Qbar) ^ (9 : ℤ) * v13 ((Hess_prim p.x p.y p.z : O13) : Qbar) *
      v13 ((lineL1 p.x p.y p.z : O13) : Qbar) ^ (13 : ℤ)) =
    v13 (ιQbar (psi1PrimVal P)) := by
  rcases Quotient.exists_rep P with ⟨t, rfl⟩
  obtain ⟨hz, _, _, hL1, hH, hL0, hqx, hF4, _⟩ := nine_factors_ne_zero t.hne t.hQ hNK
  rcases mkPt_eq_iff.mp p.hP with ⟨c, hc, hcx, hcy, hcz⟩
  have hf4 : ιQbar (F4_prim t.x t.y t.z) = c ^ 4 * ((F4_prim p.x p.y p.z : O13) : Qbar) := by
    rw [map_F4_prim, hcx, hcy, hcz, F4_prim_homog, ← coe_F4_prim13]
  have hqx' : ιQbar (qfDx t.x t.y t.z) = c ^ 3 * ((qfDx p.x p.y p.z : O13) : Qbar) := by
    rw [map_qfDx, hcx, hcy, hcz, qfDx_homog, ← coe_qfDx13]
  have hL0' : ιQbar (lineL0 t.x t.y t.z) = c * ((lineL0 p.x p.y p.z : O13) : Qbar) := by
    simp only [lineL0, map_add, map_mul, map_ofNat, hcy, hcz, coe_add13, coe_mul13, coe_three13]; ring
  have hH' : ιQbar (Hess_prim t.x t.y t.z) = c ^ 6 * ((Hess_prim p.x p.y p.z : O13) : Qbar) := by
    rw [map_Hess_prim, hcx, hcy, hcz, Hess_prim_homog, ← coe_Hess_prim13]
  have hL1' : ιQbar (lineL1 t.x t.y t.z) = c * ((lineL1 p.x p.y p.z : O13) : Qbar) := by
    simp only [lineL1, map_add, hcx, hcy, hcz, coe_add13]; ring
  have hne_z : (p.z : Qbar) ≠ 0 := fun h0 => hz (ιQbar.injective (by rw [hcz, h0, mul_zero, map_zero]))
  have hne_H : ((Hess_prim p.x p.y p.z : O13) : Qbar) ≠ 0 := fun h0 => hH (ιQbar.injective (by rw [hH', h0, mul_zero, map_zero]))
  have hne_L1 : ((lineL1 p.x p.y p.z : O13) : Qbar) ≠ 0 := fun h0 => hL1 (ιQbar.injective (by rw [hL1', h0, mul_zero, map_zero]))
  have hpsi_eq : ιQbar (psi1PrimVal (mkPt t.x t.y t.z t.hne t.hQ)) =
      (((F4_prim p.x p.y p.z : O13) : Qbar) ^ 3 * ((qfDx p.x p.y p.z : O13) : Qbar) * ((lineL0 p.x p.y p.z : O13) : Qbar) ^ 13) /
      ((p.z : Qbar) ^ 9 * ((Hess_prim p.x p.y p.z : O13) : Qbar) * ((lineL1 p.x p.y p.z : O13) : Qbar) ^ 13) := by
    rw [psi1PrimVal_mkPt]; simp only [psi1PrimNum, psi1PrimDen, map_div₀, map_mul, map_pow, hf4, hqx', hL0', hcz, hH', hL1']
    have hne_d := mul_ne_zero (mul_ne_zero (pow_ne_zero 9 hne_z) hne_H) (pow_ne_zero 13 hne_L1)
    field_simp [hc, hne_d]
  change _ = v13 (ιQbar (psi1PrimVal (mkPt t.x t.y t.z t.hne t.hQ)))
  rw [hpsi_eq, map_div₀, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  simp only [zpow_ofNat]

private lemma v13_psi2PrimVal_eq {P : QfPoint ℚ} (hNK : NotKnownRatPt P) (p : PrimPt13 (mapPt ιQbar P)) :
    (v13 ((G5_prim p.x p.y p.z : O13) : Qbar) * v13 ((p.x - p.y - p.z : O13) : Qbar)) /
    (v13 ((F4_prim p.x p.y p.z : O13) : Qbar) * v13 ((p.x - p.z : O13) : Qbar) * v13 (p.z : Qbar)) =
    v13 (ιQbar (psi2PrimVal P)) := by
  rcases Quotient.exists_rep P with ⟨t, rfl⟩
  obtain ⟨hz, hxmz, hxmymz, _, _, _, _, hF4, hG5⟩ := nine_factors_ne_zero t.hne t.hQ hNK
  rcases mkPt_eq_iff.mp p.hP with ⟨c, hc, hcx, hcy, hcz⟩
  have hsc_G5 : ιQbar (G5_prim t.x t.y t.z) = c ^ 5 * ((G5_prim p.x p.y p.z : O13) : Qbar) := by
    rw [map_G5_prim, hcx, hcy, hcz, G5_prim_homog, ← coe_G5_prim13]
  have hsc_F4 : ιQbar (F4_prim t.x t.y t.z) = c ^ 4 * ((F4_prim p.x p.y p.z : O13) : Qbar) := by
    rw [map_F4_prim, hcx, hcy, hcz, F4_prim_homog, ← coe_F4_prim13]
  have hsc_xmymz : ιQbar (t.x - t.y - t.z) = c * ((p.x - p.y - p.z : O13) : Qbar) := by simp only [map_sub, hcx, hcy, hcz, coe_sub13]; ring
  have hsc_xmz : ιQbar (t.x - t.z) = c * ((p.x - p.z : O13) : Qbar) := by simp only [map_sub, hcx, hcz, coe_sub13]; ring
  have hne_F4K : ((F4_prim p.x p.y p.z : O13) : Qbar) ≠ 0 := fun h0 => hF4 (ιQbar.injective (by rw [hsc_F4, h0, mul_zero, map_zero]))
  have hne_xmzK : ((p.x - p.z : O13) : Qbar) ≠ 0 := fun h0 => hxmz (ιQbar.injective (by rw [hsc_xmz, h0, mul_zero, map_zero]))
  have hne_zK : (p.z : Qbar) ≠ 0 := fun h0 => hz (ιQbar.injective (by rw [hcz, h0, mul_zero, map_zero]))
  have hpsi2_eq : ιQbar (psi2PrimVal (mkPt t.x t.y t.z t.hne t.hQ)) =
      -(((G5_prim p.x p.y p.z : O13) : Qbar) * ((p.x - p.y - p.z : O13) : Qbar)) /
      (((F4_prim p.x p.y p.z : O13) : Qbar) * ((p.x - p.z : O13) : Qbar) * (p.z : Qbar)) := by
    rw [psi2PrimVal_mkPt]; simp only [psi2PrimNum, psi2PrimDen, map_div₀, map_neg, map_mul, hsc_G5, hsc_xmymz, hsc_F4, hsc_xmz, hcz]
    have hne_d := mul_ne_zero (mul_ne_zero hne_F4K hne_xmzK) hne_zK
    field_simp [hc, hne_d]
  change _ = v13 (ιQbar (psi2PrimVal (mkPt t.x t.y t.z t.hne t.hQ)))
  rw [hpsi2_eq, map_div₀, Valuation.map_neg, map_mul, map_mul, map_mul]

private lemma not_mem_of_mapDiv_not_mem13 {Q : QfPoint ℚ} {D : Stage2.Div ℚ}
    (h : ptPlace (mapPt ιQbar Q) ∉ (mapDiv ιQbar D).support) : ptPlace Q ∉ D.support := by
  rw [notMem_support_iff] at h ⊢; rwa [mapDiv_ptPlace_apply_self] at h

/-- Disjointness of `ptDiff P P0` and `Eclean1 P` for any non-known rational point `P`. -/
theorem disjoint_ptDiff_Eclean1 (P : QfPoint ℚ) (hNK : NotKnownRatPt P) :
    Disjoint (ptDiff P (P0_pt ℚ)).1.support (Eclean1 P).1.support := by
  obtain ⟨p⟩ := exists_primPt13 (mapPt ιQbar P)
  have hA := pairS13_sub_T2Div hNK p
  have hC := pairS13_sub_tanResDiv hNK p
  exact disj_ptDiff_Eclean1_13 hNK
    (not_mem_of_mapDiv_not_mem13 hA.1) (not_mem_of_mapDiv_not_mem13 (by rw [mapPt_P0]; exact hA.2.1))
    (not_mem_of_mapDiv_not_mem13 hC.1) (not_mem_of_mapDiv_not_mem13 (by rw [mapPt_P0]; exact hC.2.1))

/-- Disjointness of `ptDiff P P0` and `Eclean2 P` for any non-known rational point `P`. -/
theorem disjoint_ptDiff_Eclean2 (P : QfPoint ℚ) (hNK : NotKnownRatPt P) :
    Disjoint (ptDiff P (P0_pt ℚ)).1.support (Eclean2 P).1.support := by
  obtain ⟨p⟩ := exists_primPt13 (mapPt ιQbar P)
  have hA := pairS13_sub_T2Div hNK p
  have hB := pairS13_sub_T3DivPt hNK p
  exact disj_ptDiff_Eclean2_13 hNK
    (not_mem_of_mapDiv_not_mem13 hA.1) (not_mem_of_mapDiv_not_mem13 (by rw [mapPt_P0]; exact hA.2.1))
    (not_mem_of_mapDiv_not_mem13 hB.1) (not_mem_of_mapDiv_not_mem13 (by rw [mapPt_P0]; exact hB.2.1))

/-- **Exact `q = 13` Away-Height Identity 1** (ZERO correction term!). -/
theorem inter13_Eclean1 (P : QfPoint ℚ) (hNK : NotKnownRatPt P) :
    inter13 (ptDiff P (P0_pt ℚ)) (Eclean1 P) = padicValRat 13 (psi1PrimVal P) := by
  let PK := mapPt ιQbar P
  obtain ⟨p⟩ := exists_primPt13 PK
  have hA := pairS13_sub_T2Div hNK p
  have hC := pairS13_sub_tanResDiv hNK p
  have hD := pairS13_sub_D0_alt hNK p
  have hdisj := disj_ptDiff_Eclean1_13 hNK
    (not_mem_of_mapDiv_not_mem13 hA.1) (not_mem_of_mapDiv_not_mem13 (by rw [mapPt_P0]; exact hA.2.1))
    (not_mem_of_mapDiv_not_mem13 hC.1) (not_mem_of_mapDiv_not_mem13 (by rw [mapPt_P0]; exact hC.2.1))
  have hbridge := v13_inter13_eq_pairS13_div hNK.1 (Eclean1 P) hdisj
  obtain ⟨hz, _, _, hF4, _⟩ := primPt13_nine_factors_ne_zero hNK p
  have hF4_val : pairS13 PK (mapDiv ιQbar (divHom 4 (mapV 4 aZQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ))) =
      v13 ((F4_prim p.x p.y p.z : O13) : Qbar) := by
    have hev : evalV 4 (mapV 4 iZO13 F4_V4_prim) p.x p.y p.z = F4_prim p.x p.y p.z := evalV_F4_V4_prim p.x p.y p.z
    rw [pairS13_primIntForm p F4_V4_prim (mapV_F4_V4_prim_ne_zero k13) (mapV_F4_V4_prim_ne_zero ℚ) (hev.symm ▸ hF4), hev]
  have hknown := ptInter13_P0_known
  -- Support non-membership facts for `pairS13_add`/`pairS13_sub`/`pairS13_zsmul`
  have h10 : ptPlace (P1_pt Qbar) ≠ ptPlace (P0_pt Qbar) := fun h => by rcases mkPt_eq_iff.mp (ptPlace_injective Qbar h) with ⟨_, _, _, hy, _⟩; simp at hy
  have h40 : ptPlace (P4_pt Qbar) ≠ ptPlace (P0_pt Qbar) := fun h => by rcases mkPt_eq_iff.mp (ptPlace_injective Qbar h) with ⟨_, _, _, hy, _⟩; simp at hy
  have h1P : ptPlace (P1_pt Qbar) ≠ ptPlace PK := fun h => hNK.2.1 (mapPt_injective ιQbar ((mapPt_P1 ιQbar).trans (ptPlace_injective Qbar h)).symm)
  have h4P : ptPlace (P4_pt Qbar) ≠ ptPlace PK := fun h => hNK.2.2.2.2.1 (mapPt_injective ιQbar ((mapPt_P4 ιQbar).trans (ptPlace_injective Qbar h)).symm)
  have h0P : ptPlace (P0_pt Qbar) ≠ ptPlace PK := fun h => hNK.1 (mapPt_injective ιQbar ((mapPt_P0 ιQbar).trans (ptPlace_injective Qbar h)).symm)
  have hnot_D0_P : ptPlace PK ∉ (mapDiv ιQbar D0_alt).support := by
    rw [notMem_support_iff, mapDiv_ptPlace_apply_self]
    exact notMem_support_iff.mp (notMem_D0_alt_13 hNK).1
  have hnot_D0_P0 : ptPlace (P0_pt Qbar) ∉ (mapDiv ιQbar D0_alt).support := by
    rw [show P0_pt Qbar = mapPt ιQbar (P0_pt ℚ) from (mapPt_P0 ιQbar).symm, notMem_support_iff, mapDiv_ptPlace_apply_self]
    exact notMem_support_iff.mp (notMem_D0_alt_13 hNK).2
  have hnot_sup : ∀ {A : QfPoint Qbar} {D1 D2 : Stage2.Div Qbar}, ptPlace A ∉ D1.support → ptPlace A ∉ D2.support →
      ptPlace A ∉ (D1 + D2).support ∧ ptPlace A ∉ (D1 - D2).support := fun h1 h2 =>
    ⟨fun hm => (Finset.mem_union.mp (support_add hm)).elim h1 h2,
     fun hm => (Finset.mem_union.mp (Finsupp.support_sub hm)).elim h1 h2⟩
  have hnot_smul : ∀ {A : QfPoint Qbar} (k : ℤ) {D1 : Stage2.Div Qbar}, ptPlace A ∉ D1.support →
      ptPlace A ∉ (k • D1).support := fun {_A} k {_D1} h1 hm => h1 (Finsupp.support_smul hm)
  have hP_s1 : ptPlace PK ∉ (single (ptPlace (P1_pt Qbar)) (1 : ℤ)).support := by simp [h1P.symm]
  have hP_s4 : ptPlace PK ∉ (single (ptPlace (P4_pt Qbar)) (1 : ℤ)).support := by simp [h4P.symm]
  have hP_s0 : ptPlace PK ∉ (single (ptPlace (P0_pt Qbar)) (1 : ℤ)).support := by simp [h0P.symm]
  have h0_s1 : ptPlace (P0_pt Qbar) ∉ (single (ptPlace (P1_pt Qbar)) (1 : ℤ)).support := by simp [h10.symm]
  have h0_s4 : ptPlace (P0_pt Qbar) ∉ (single (ptPlace (P4_pt Qbar)) (1 : ℤ)).support := by simp [h40.symm]
  have hP_T2_3 := hnot_smul 3 hA.1; have hP_a := (hnot_sup hP_T2_3 hC.1).2
  have hP_b := (hnot_sup hP_a (hnot_smul 3 hP_s1)).1; have hP_c := (hnot_sup hP_b (hnot_smul 3 hP_s4)).1
  have h0_T2_3 := hnot_smul 3 hA.2.1; have h0_a := (hnot_sup h0_T2_3 hC.2.1).2
  have h0_b := (hnot_sup h0_a (hnot_smul 3 h0_s1)).1; have h0_c := (hnot_sup h0_b (hnot_smul 3 h0_s4)).1
  have hLHS_exp : pairS13 PK (mapDiv ιQbar (Eclean1 P).1) / pairS13 (P0_pt Qbar) (mapDiv ιQbar (Eclean1 P).1) =
      (pairS13 PK (mapDiv ιQbar (fixA1 - fixA2)) ^ (3 : ℤ) * ptInter13 PK (P1_pt Qbar) ^ (3 : ℤ) *
        ptInter13 PK (P4_pt Qbar) ^ (3 : ℤ) * ptInter13 PK (P0_pt Qbar) ^ (-15 : ℤ)) *
      (v13 ((qfDx p.x p.y p.z : O13) : Qbar) / v13 ((Hess_prim p.x p.y p.z : O13) : Qbar)) *
      (v13 ((lineL0 p.x p.y p.z : O13) : Qbar) / v13 ((lineL1 p.x p.y p.z : O13) : Qbar)) ^ (13 : ℤ) := by
    dsimp only [Eclean1]
    conv_lhs => simp only [map_sub, map_add, map_zsmul, mapDiv_ptPlace, mapPt_P1, mapPt_P4]
    rw [pairS13_sub hP_c (hnot_smul 13 hnot_D0_P), pairS13_add hP_b (hnot_smul 3 hP_s4),
      pairS13_add hP_a (hnot_smul 3 hP_s1), pairS13_sub hP_T2_3 hC.1,
      pairS13_zsmul 3 hA.1, pairS13_zsmul 3 hP_s1, pairS13_zsmul 3 hP_s4, pairS13_zsmul 13 hnot_D0_P,
      pairS13_single_one, pairS13_single_one,
      pairS13_sub h0_c (hnot_smul 13 hnot_D0_P0), pairS13_add h0_b (hnot_smul 3 h0_s4),
      pairS13_add h0_a (hnot_smul 3 h0_s1), pairS13_sub h0_T2_3 hC.2.1,
      pairS13_zsmul 3 hA.2.1, pairS13_zsmul 3 h0_s1, pairS13_zsmul 3 h0_s4, pairS13_zsmul 13 hnot_D0_P0,
      pairS13_single_one, pairS13_single_one, hknown.1, hknown.2.2, one_zpow, mul_one, mul_one]
    have hneA0 := pairS13_ne_zero hA.2.1; have hneC0 := pairS13_ne_zero hC.2.1; have hneD0 := pairS13_ne_zero hnot_D0_P0
    have hneCP := pairS13_ne_zero hC.1; have hneDP := pairS13_ne_zero hnot_D0_P
    have hne_pt0 : ptInter13 PK (P0_pt Qbar) ≠ 0 := (ptInter13_ne_zero_iff _ _).mpr (fun h => h0P (congrArg ptPlace h.symm))
    have hne_H : v13 ((Hess_prim p.x p.y p.z : O13) : Qbar) ≠ 0 := by
      have := hC.2.2; intro h0; rw [h0, zero_div, zero_mul] at this
      exact div_ne_zero hneCP hneC0 this
    have hne_L1 : v13 ((lineL1 p.x p.y p.z : O13) : Qbar) ≠ 0 := by
      have := hD; intro h0; rw [h0, zero_div, zero_mul] at this
      exact div_ne_zero hneDP hneD0 this
    have hne_qx : v13 ((qfDx p.x p.y p.z : O13) : Qbar) ≠ 0 := by
      have := hC.2.2; intro h0; rw [h0, div_zero, zero_mul] at this
      exact div_ne_zero hneCP hneC0 this
    have hne_L0 : v13 ((lineL0 p.x p.y p.z : O13) : Qbar) ≠ 0 := by
      have := hD; intro h0; rw [h0, div_zero, zero_mul] at this
      exact div_ne_zero hneDP hneD0 this
    have hA' : pairS13 PK (mapDiv ιQbar (T2Div (single (ptPlace P) 1))) =
        pairS13 PK (mapDiv ιQbar (fixA1 - fixA2)) * pairS13 (P0_pt Qbar) (mapDiv ιQbar (T2Div (single (ptPlace P) 1))) :=
      (div_eq_iff hneA0).mp hA.2.2
    have hC' : pairS13 PK (mapDiv ιQbar (tanResDiv P)) =
        (v13 ((Hess_prim p.x p.y p.z : O13) : Qbar) / v13 ((qfDx p.x p.y p.z : O13) : Qbar) *
          (ptInter13 PK (P0_pt Qbar)) ^ 2) * pairS13 (P0_pt Qbar) (mapDiv ιQbar (tanResDiv P)) :=
      (div_eq_iff hneC0).mp hC.2.2
    have hD' : pairS13 PK (mapDiv ιQbar D0_alt) =
        (v13 ((lineL1 p.x p.y p.z : O13) : Qbar) / v13 ((lineL0 p.x p.y p.z : O13) : Qbar) *
          ptInter13 PK (P0_pt Qbar)) * pairS13 (P0_pt Qbar) (mapDiv ιQbar D0_alt) :=
      (div_eq_iff hneD0).mp hD
    rw [hA', hC', hD']
    simp only [mul_zpow, div_zpow, zpow_neg, zpow_ofNat]
    field_simp [hneA0, hneC0, hneD0, hne_pt0, hne_H, hne_qx, hne_L1, hne_L0]
  have hnot_fix := not_mem_fix_13 hNK
  have hP_f12 : ptPlace PK ∉ (mapDiv ιQbar (fixA1 - fixA2)).support := by
    rw [map_sub]; exact (hnot_sup (by rw [notMem_support_iff, mapDiv_ptPlace_apply_self]; exact notMem_support_iff.mp hnot_fix.1)
      (by rw [notMem_support_iff, mapDiv_ptPlace_apply_self]; exact notMem_support_iff.mp hnot_fix.2.1)).2
  have hcancel_lhs : pairS13 PK (mapDiv ιQbar (fixA1 - fixA2)) ^ (3 : ℤ) * ptInter13 PK (P1_pt Qbar) ^ (3 : ℤ) *
        ptInter13 PK (P4_pt Qbar) ^ (3 : ℤ) * ptInter13 PK (P0_pt Qbar) ^ (-15 : ℤ) =
      pairS13 PK (mapDiv ιQbar ((3 : ℤ) • (fixA1 - fixA2) + (3 : ℤ) • single (ptPlace (P1_pt ℚ)) 1 +
        (3 : ℤ) • single (ptPlace (P4_pt ℚ)) 1 - (15 : ℤ) • single (ptPlace (P0_pt ℚ)) 1)) := by
    conv_rhs =>
      simp only [map_sub, map_add, map_zsmul, mapDiv_ptPlace, mapPt_P0, mapPt_P1, mapPt_P4]
      rw [← map_sub (mapDiv ιQbar) fixA1 fixA2]
    have h1 := hnot_smul 3 hP_f12; have h2 := (hnot_sup h1 (hnot_smul 3 hP_s1)).1; have h3 := (hnot_sup h2 (hnot_smul 3 hP_s4)).1
    rw [pairS13_sub h3 (hnot_smul 15 hP_s0), pairS13_add h2 (hnot_smul 3 hP_s4), pairS13_add h1 (hnot_smul 3 hP_s1),
      pairS13_zsmul 3 hP_f12, pairS13_zsmul 3 hP_s1, pairS13_zsmul 3 hP_s4, pairS13_zsmul 15 hP_s0,
      pairS13_single_one, pairS13_single_one, pairS13_single_one, zpow_neg, div_eq_mul_inv]
  have hnot_F4 : ptPlace PK ∉ (mapDiv ιQbar (divHom 4 (mapV 4 aZQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ))).support := by
    have hne := (Valuation.ne_zero_iff v13).mpr (iO13_ne hF4); rw [← hF4_val] at hne
    intro hm; exact hne (by
      have hpos : 0 < (mapDiv ιQbar (divHom 4 (mapV 4 aZQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ))) (ptPlace PK) := by
        have h1 := div_nonneg_apply (mapDiv_nonneg ιQbar (divHom_nonneg 4 (mapV 4 aZQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ))) (ptPlace PK)
        have h2 := mem_support_iff.mp hm; omega
      have hself : ptInter13 PK PK = 0 := not_ne_iff.mp ((ptInter13_ne_zero_iff PK PK).not.mpr (not_not.mpr rfl))
      rw [pairS13, Finset.prod_eq_zero hm]
      rw [ptOfPlaceQbar_ptPlace, hself, zero_zpow _ (ne_of_gt hpos)])
  have hnot_HZ : ptPlace PK ∉ (mapDiv ιQbar (H_Z ℚ)).support := by
    rw [H_Z_eq_sum_inf_gen ℚ, map_add, map_add, map_zsmul, ← ptPlace_P0, ← ptPlace_P1, ← ptPlace_P2,
      mapDiv_ptPlace, mapDiv_ptPlace, mapDiv_ptPlace, mapPt_P0, mapPt_P1, mapPt_P2]
    have h2P : ptPlace (P2_pt Qbar) ≠ ptPlace PK := fun h => hNK.2.2.1 (mapPt_injective ιQbar ((mapPt_P2 ιQbar).trans (ptPlace_injective Qbar h)).symm)
    have hP_s2 : ptPlace PK ∉ (single (ptPlace (P2_pt Qbar)) (1 : ℤ)).support := by simp [h2P.symm]
    exact (hnot_sup (hnot_sup (hnot_smul 2 hP_s0) hP_s1).1 hP_s2).1
  rw [hcancel_lhs, div_cancel_Eclean1, map_sub, map_zsmul, map_zsmul,
    pairS13_sub (hnot_smul 3 hnot_F4) (hnot_smul 9 hnot_HZ), pairS13_zsmul 3 hnot_F4, pairS13_zsmul 9 hnot_HZ,
    hF4_val, pairS13_H_Z p hz] at hLHS_exp
  have hRHS_eq : pairS13 PK (mapDiv ιQbar (Eclean1 P).1) / pairS13 (P0_pt Qbar) (mapDiv ιQbar (Eclean1 P).1) =
      v13 (ιQbar (psi1PrimVal P)) := by
    rw [hLHS_exp, ← v13_psi1PrimVal_eq hNK p, div_zpow, mul_div_mul_comm, mul_div_mul_comm]
  rw [hRHS_eq] at hbridge
  change _ = v13 ((psi1PrimVal P : ℚ) : Qbar) at hbridge
  rw [v13_rat_eq_pow (psi1PrimVal P) (psi1PrimVal_ne_zero hNK)] at hbridge
  exact v13_zpow_inj hbridge

/-- **Exact `q = 13` Away-Height Identity 2** (ZERO correction term!). -/
theorem inter13_Eclean2 (P : QfPoint ℚ) (hNK : NotKnownRatPt P) :
    inter13 (ptDiff P (P0_pt ℚ)) (Eclean2 P) = padicValRat 13 (psi2PrimVal P) := by
  let PK := mapPt ιQbar P
  obtain ⟨p⟩ := exists_primPt13 PK
  have hA := pairS13_sub_T2Div hNK p
  have hB := pairS13_sub_T3DivPt hNK p
  have hdisj := disj_ptDiff_Eclean2_13 hNK
    (not_mem_of_mapDiv_not_mem13 hA.1) (not_mem_of_mapDiv_not_mem13 (by rw [mapPt_P0]; exact hA.2.1))
    (not_mem_of_mapDiv_not_mem13 hB.1) (not_mem_of_mapDiv_not_mem13 (by rw [mapPt_P0]; exact hB.2.1))
  have hbridge := v13_inter13_eq_pairS13_div hNK.1 (Eclean2 P) hdisj
  obtain ⟨hz, hxmz, hxmymz, hF4, hG5⟩ := primPt13_nine_factors_ne_zero hNK p
  have hG5_val : pairS13 PK (mapDiv ιQbar (divHom 5 (mapV 5 aZQ G5_V5_prim) (mapV_G5_V5_prim_ne_zero ℚ))) =
      v13 ((G5_prim p.x p.y p.z : O13) : Qbar) := by
    have hev : evalV 5 (mapV 5 iZO13 G5_V5_prim) p.x p.y p.z = G5_prim p.x p.y p.z := evalV_G5_V5_prim p.x p.y p.z
    rw [pairS13_primIntForm p G5_V5_prim (mapV_G5_V5_prim_ne_zero k13) (mapV_G5_V5_prim_ne_zero ℚ) (hev.symm ▸ hG5), hev]
  have hF4_val : pairS13 PK (mapDiv ιQbar (divHom 4 (mapV 4 aZQ F4_V4_prim) (mapV_F4_V4_prim_ne_zero ℚ))) =
      v13 ((F4_prim p.x p.y p.z : O13) : Qbar) := by
    have hev : evalV 4 (mapV 4 iZO13 F4_V4_prim) p.x p.y p.z = F4_prim p.x p.y p.z := evalV_F4_V4_prim p.x p.y p.z
    rw [pairS13_primIntForm p F4_V4_prim (mapV_F4_V4_prim_ne_zero k13) (mapV_F4_V4_prim_ne_zero ℚ) (hev.symm ▸ hF4), hev]
  have hxmymz_val : pairS13 PK (mapDiv ιQbar (divHom 1 certLineXmYmZ_V1 certLineXmYmZ_ne_zero_q)) =
      v13 ((p.x - p.y - p.z : O13) : Qbar) := by
    have heqQ : mapV 1 aZQ (linFormV1 1 (-1) (-1)) = certLineXmYmZ_V1 := by simp [certLineXmYmZ_V1, mapV_linFormV1]
    have hev : evalV 1 (mapV 1 iZO13 (linFormV1 1 (-1) (-1))) p.x p.y p.z = p.x - p.y - p.z := by
      rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ p.hQ]; simp; ring
    rw [← dHc13 (heqQ.symm ▸ certLineXmYmZ_ne_zero_q) certLineXmYmZ_ne_zero_q heqQ,
      pairS13_primIntForm p (linFormV1 1 (-1) (-1))
        (by rw [mapV_linFormV1, map_one]; exact lin_ne_zero_of_coords (Or.inl one_ne_zero))
        (heqQ.symm ▸ certLineXmYmZ_ne_zero_q) (hev.symm ▸ hxmymz), hev]
  have hxmz_val : pairS13 PK (mapDiv ιQbar (divHom 1 certLineXmZ_V1 certLineXmZ_ne_zero_q)) =
      v13 ((p.x - p.z : O13) : Qbar) := by
    have heqQ : mapV 1 aZQ (linFormV1 1 0 (-1)) = certLineXmZ_V1 := by simp [certLineXmZ_V1, mapV_linFormV1]
    have hev : evalV 1 (mapV 1 iZO13 (linFormV1 1 0 (-1))) p.x p.y p.z = p.x - p.z := by
      rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ p.hQ]; simp; ring
    rw [← dHc13 (heqQ.symm ▸ certLineXmZ_ne_zero_q) certLineXmZ_ne_zero_q heqQ,
      pairS13_primIntForm p (linFormV1 1 0 (-1))
        (by rw [mapV_linFormV1, map_one]; exact lin_ne_zero_of_coords (Or.inl one_ne_zero))
        (heqQ.symm ▸ certLineXmZ_ne_zero_q) (hev.symm ▸ hxmz), hev]
  have hknown := ptInter13_P0_known
  have hnot_sup : ∀ {A : QfPoint Qbar} {D1 D2 : Stage2.Div Qbar}, ptPlace A ∉ D1.support → ptPlace A ∉ D2.support →
      ptPlace A ∉ (D1 + D2).support ∧ ptPlace A ∉ (D1 - D2).support := fun h1 h2 =>
    ⟨fun hm => (Finset.mem_union.mp (support_add hm)).elim h1 h2,
     fun hm => (Finset.mem_union.mp (Finsupp.support_sub hm)).elim h1 h2⟩
  have hnot_smul : ∀ {A : QfPoint Qbar} (k : ℤ) {D1 : Stage2.Div Qbar}, ptPlace A ∉ D1.support →
      ptPlace A ∉ (k • D1).support := fun {_A} k {_D1} h1 hm => h1 (Finsupp.support_smul hm)
  have h10 : ptPlace (P1_pt Qbar) ≠ ptPlace (P0_pt Qbar) := fun h => by rcases mkPt_eq_iff.mp (ptPlace_injective Qbar h) with ⟨_, _, _, hy, _⟩; simp at hy
  have h20 : ptPlace (P2_pt Qbar) ≠ ptPlace (P0_pt Qbar) := fun h => by rcases mkPt_eq_iff.mp (ptPlace_injective Qbar h) with ⟨_, _, _, hy, _⟩; simp at hy
  have h40 : ptPlace (P4_pt Qbar) ≠ ptPlace (P0_pt Qbar) := fun h => by rcases mkPt_eq_iff.mp (ptPlace_injective Qbar h) with ⟨_, _, _, hy, _⟩; simp at hy
  have h1P : ptPlace (P1_pt Qbar) ≠ ptPlace PK := fun h => hNK.2.1 (mapPt_injective ιQbar ((mapPt_P1 ιQbar).trans (ptPlace_injective Qbar h)).symm)
  have h2P : ptPlace (P2_pt Qbar) ≠ ptPlace PK := fun h => hNK.2.2.1 (mapPt_injective ιQbar ((mapPt_P2 ιQbar).trans (ptPlace_injective Qbar h)).symm)
  have h4P : ptPlace (P4_pt Qbar) ≠ ptPlace PK := fun h => hNK.2.2.2.2.1 (mapPt_injective ιQbar ((mapPt_P4 ιQbar).trans (ptPlace_injective Qbar h)).symm)
  have h0P : ptPlace (P0_pt Qbar) ≠ ptPlace PK := fun h => hNK.1 (mapPt_injective ιQbar ((mapPt_P0 ιQbar).trans (ptPlace_injective Qbar h)).symm)
  have hP_s1 : ptPlace PK ∉ (single (ptPlace (P1_pt Qbar)) (1 : ℤ)).support := by simp [h1P.symm]
  have hP_s2 : ptPlace PK ∉ (single (ptPlace (P2_pt Qbar)) (1 : ℤ)).support := by simp [h2P.symm]
  have hP_s4 : ptPlace PK ∉ (single (ptPlace (P4_pt Qbar)) (1 : ℤ)).support := by simp [h4P.symm]
  have hP_s0 : ptPlace PK ∉ (single (ptPlace (P0_pt Qbar)) (1 : ℤ)).support := by simp [h0P.symm]
  have h0_s1 : ptPlace (P0_pt Qbar) ∉ (single (ptPlace (P1_pt Qbar)) (1 : ℤ)).support := by simp [h10.symm]
  have h0_s2 : ptPlace (P0_pt Qbar) ∉ (single (ptPlace (P2_pt Qbar)) (1 : ℤ)).support := by simp [h20.symm]
  have h0_s4 : ptPlace (P0_pt Qbar) ∉ (single (ptPlace (P4_pt Qbar)) (1 : ℤ)).support := by simp [h40.symm]
  have hP_a := (hnot_sup hB.1 hA.1).2; have hP_b := (hnot_sup hP_a hP_s1).2; have hP_c := (hnot_sup hP_b (hnot_smul 2 hP_s2)).1
  have h0_a := (hnot_sup hB.2.1 hA.2.1).2; have h0_b := (hnot_sup h0_a h0_s1).2; have h0_c := (hnot_sup h0_b (hnot_smul 2 h0_s2)).1
  have hnot_fix := not_mem_fix_13 hNK
  have hP_fA : ptPlace PK ∉ (mapDiv ιQbar (fixA1 - fixA2)).support := by
    rw [map_sub]; exact (hnot_sup (by rw [notMem_support_iff, mapDiv_ptPlace_apply_self]; exact notMem_support_iff.mp hnot_fix.1)
      (by rw [notMem_support_iff, mapDiv_ptPlace_apply_self]; exact notMem_support_iff.mp hnot_fix.2.1)).2
  have hP_fB : ptPlace PK ∉ (mapDiv ιQbar (fixB1 - fixB2)).support := by
    rw [map_sub]; exact (hnot_sup (by rw [notMem_support_iff, mapDiv_ptPlace_apply_self]; exact notMem_support_iff.mp hnot_fix.2.2.1)
      (by rw [notMem_support_iff, mapDiv_ptPlace_apply_self]; exact notMem_support_iff.mp hnot_fix.2.2.2)).2
  have hLHS_exp : pairS13 PK (mapDiv ιQbar (Eclean2 P).1) / pairS13 (P0_pt Qbar) (mapDiv ιQbar (Eclean2 P).1) =
      pairS13 PK (mapDiv ιQbar ((fixB1 - fixB2) - (fixA1 - fixA2) - single (ptPlace (P1_pt ℚ)) 1 +
        (2 : ℤ) • single (ptPlace (P2_pt ℚ)) 1 - (2 : ℤ) • single (ptPlace (P4_pt ℚ)) 1)) := by
    dsimp only [Eclean2]
    conv_lhs => simp only [map_sub, map_add, map_zsmul, mapDiv_ptPlace, mapPt_P1, mapPt_P2, mapPt_P4]
    conv_rhs =>
      simp only [map_sub, map_add, map_zsmul, mapDiv_ptPlace, mapPt_P1, mapPt_P2, mapPt_P4]
      rw [← map_sub (mapDiv ιQbar) fixA1 fixA2, ← map_sub (mapDiv ιQbar) fixB1 fixB2]
    have h1 := (hnot_sup hP_fB hP_fA).2; have h2 := (hnot_sup h1 hP_s1).2; have h3 := (hnot_sup h2 (hnot_smul 2 hP_s2)).1
    rw [pairS13_sub hP_c (hnot_smul 2 hP_s4), pairS13_add hP_b (hnot_smul 2 hP_s2), pairS13_sub hP_a hP_s1, pairS13_sub hB.1 hA.1,
      pairS13_zsmul 2 hP_s2, pairS13_zsmul 2 hP_s4, pairS13_single_one, pairS13_single_one, pairS13_single_one,
      pairS13_sub h0_c (hnot_smul 2 h0_s4), pairS13_add h0_b (hnot_smul 2 h0_s2), pairS13_sub h0_a h0_s1, pairS13_sub hB.2.1 hA.2.1,
      pairS13_zsmul 2 h0_s2, pairS13_zsmul 2 h0_s4, pairS13_single_one, pairS13_single_one, pairS13_single_one,
      hknown.1, hknown.2.1, hknown.2.2, one_zpow, div_one, mul_one, div_one,
      pairS13_sub h3 (hnot_smul 2 hP_s4), pairS13_add h2 (hnot_smul 2 hP_s2), pairS13_sub h1 hP_s1, pairS13_sub hP_fB hP_fA,
      pairS13_zsmul 2 hP_s2, pairS13_zsmul 2 hP_s4, pairS13_single_one, pairS13_single_one, pairS13_single_one]
    have hneA0 := pairS13_ne_zero hA.2.1; have hneB0 := pairS13_ne_zero hB.2.1
    have hA' := (div_eq_iff hneA0).mp hA.2.2; have hB' := (div_eq_iff hneB0).mp hB.2.2
    rw [hA', hB']
    have hne_fA := pairS13_ne_zero hP_fA
    have hne_s1 : ptInter13 PK (P1_pt Qbar) ≠ 0 := (ptInter13_ne_zero_iff _ _).mpr (fun h => h1P (congrArg ptPlace h.symm))
    have hne_s4 : ptInter13 PK (P4_pt Qbar) ≠ 0 := (ptInter13_ne_zero_iff _ _).mpr (fun h => h4P (congrArg ptPlace h.symm))
    simp only [zpow_ofNat]
    dsimp only [PK] at hne_fA hne_s1 hne_s4 ⊢
    field_simp [hneA0, hneB0, hne_fA, hne_s1, hne_s4]
  have hnot_of_nz : ∀ {D0 : Stage2.Div ℚ}, 0 ≤ D0 → pairS13 PK (mapDiv ιQbar D0) ≠ 0 → ptPlace PK ∉ (mapDiv ιQbar D0).support :=
    fun {D0} hD0 hne hm => hne (by
      have hpos : 0 < (mapDiv ιQbar D0) (ptPlace PK) := by
        have h1 := div_nonneg_apply (mapDiv_nonneg ιQbar hD0) (ptPlace PK); have h2 := mem_support_iff.mp hm; omega
      have hself : ptInter13 PK PK = 0 := not_ne_iff.mp ((ptInter13_ne_zero_iff PK PK).not.mpr (not_not.mpr rfl))
      rw [pairS13, Finset.prod_eq_zero hm]
      rw [ptOfPlaceQbar_ptPlace, hself, zero_zpow _ (ne_of_gt hpos)])
  have hnot_G5 := hnot_of_nz (divHom_nonneg 5 _ _) (by rw [hG5_val]; exact (Valuation.ne_zero_iff v13).mpr (iO13_ne hG5))
  have hnot_xmymz := hnot_of_nz (divHom_nonneg 1 _ _) (by rw [hxmymz_val]; exact (Valuation.ne_zero_iff v13).mpr (iO13_ne hxmymz))
  have hnot_F4 := hnot_of_nz (divHom_nonneg 4 _ _) (by rw [hF4_val]; exact (Valuation.ne_zero_iff v13).mpr (iO13_ne hF4))
  have hnot_xmz := hnot_of_nz (divHom_nonneg 1 _ _) (by rw [hxmz_val]; exact (Valuation.ne_zero_iff v13).mpr (iO13_ne hxmz))
  have hnot_HZ : ptPlace PK ∉ (mapDiv ιQbar (H_Z ℚ)).support := by
    rw [H_Z_eq_sum_inf_gen ℚ, map_add, map_add, map_zsmul, ← ptPlace_P0, ← ptPlace_P1, ← ptPlace_P2,
      mapDiv_ptPlace, mapDiv_ptPlace, mapDiv_ptPlace, mapPt_P0, mapPt_P1, mapPt_P2]
    exact (hnot_sup (hnot_sup (hnot_smul 2 hP_s0) hP_s1).1 hP_s2).1
  rw [div_cancel_Eclean2 (certLineXmYmZ_ne_zero := certLineXmYmZ_ne_zero_q) (certLineXmZ_ne_zero := certLineXmZ_ne_zero_q),
    map_sub, map_sub, map_sub, map_add] at hLHS_exp
  have ha1 := (hnot_sup hnot_G5 hnot_xmymz).1; have ha2 := (hnot_sup ha1 hnot_F4).2; have ha3 := (hnot_sup ha2 hnot_xmz).2
  rw [pairS13_sub ha3 hnot_HZ, pairS13_sub ha2 hnot_xmz, pairS13_sub ha1 hnot_F4, pairS13_add hnot_G5 hnot_xmymz,
    hG5_val, hxmymz_val, hF4_val, hxmz_val, pairS13_H_Z p hz] at hLHS_exp
  have hRHS_eq : pairS13 PK (mapDiv ιQbar (Eclean2 P).1) / pairS13 (P0_pt Qbar) (mapDiv ιQbar (Eclean2 P).1) =
      v13 (ιQbar (psi2PrimVal P)) := by
    rw [hLHS_exp, ← v13_psi2PrimVal_eq hNK p, div_div, div_div, mul_assoc]
  rw [hRHS_eq] at hbridge
  change _ = v13 ((psi2PrimVal P : ℚ) : Qbar) at hbridge
  rw [v13_rat_eq_pow (psi2PrimVal P) (psi2PrimVal_ne_zero hNK)] at hbridge
  exact v13_zpow_inj hbridge

end BdmtvSplitCartan13.Stage4

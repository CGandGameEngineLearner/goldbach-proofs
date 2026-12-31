import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimGoldenNu
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimVacantRel
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ColemanGrossHeight

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4: Away-From-7 Heights and All 11 Base Heights `baseHeightW5`

Computes the away-from-7 local heights `hAwaySum (basisDiv0Q i) (WBasisQ k)` for all 9 basis pairs
`(P_i - P_0, W_k)` (`i, k ∈ Fin 3`), showing `inter13 = 0` and `interGood q = 0` for all `q ≥ 5`,
with explicit movers for the 7 nonzero pairs at `q ∈ {2, 3}`. Then combines `hGlob_eq_decomp`,
the rational curve relations (`P5, P3, P6`), and the cubic/linear vacant relations (`V2, V0, V1, V3`)
to prove `toZModPow5_h7LocQ7_base_WBasis` for all 11 disks `Q : Disk11` and all `k : Fin 3`.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Classical

private lemma prime2_fact : Fact (Nat.Prime 2) := ⟨by decide⟩
private lemma prime3_fact : Fact (Nat.Prime 3) := ⟨by decide⟩
private lemma prime5_fact : Fact (Nat.Prime 5) := ⟨by decide⟩
private lemma zmod2_13_fact : Fact ((13 : ZMod 2) ≠ 0) := ⟨by decide⟩
local instance : Fact ((13 : ZMod 2) ≠ 0) := zmod2_13_fact
private lemma zmod3_13_fact : Fact ((13 : ZMod 3) ≠ 0) := ⟨by decide⟩
private lemma zmod5_13_fact : Fact ((13 : ZMod 5) ≠ 0) := ⟨by decide⟩
private lemma zmod5_2_ne : (2 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_3_ne : (3 : ZMod 5) ≠ 0 := by decide
private lemma zmod2_3_ne : (3 : ZMod 2) ≠ 0 := by decide
private lemma zmod3_2_ne : (2 : ZMod 3) ≠ 0 := by decide

private lemma divHom_congr_eq {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (d : ℕ)
    {u v : Stage2.V d F} (h : u = v) (hu : u ≠ 0) (hv : v ≠ 0) :
    divHom d u hu = divHom d v hv := by subst h; rfl

/-! ## Compact Linear-Form & Rational-Point Helpers -/

private lemma linFormV1_ne_zero_of_eval {F : Type*} [Field F] {a b c x y z : F}
    (hQ : qfPoly x y z = 0) (hev : a * x + b * y + c * z ≠ 0) :
    linFormV1 a b c ≠ 0 := fun h0 => by
  have h := evalV_linFormV1 a b c x y z hQ
  rw [h0, evalV_zero] at h; exact hev h.symm

private lemma mapPt_P0 {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    mapPt φ (P0_pt F) = P0_pt L :=
  mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩

private lemma mapPt_goldBasePt {F L : Type*} [Field F] [Field L] (φ : F →+* L) (l : Fin 4) :
    mapPt φ (goldBasePt F l) = goldBasePt L l := by
  match l with
  | 0 => exact mapPt_P0 φ
  | 1 => exact mapPt_P1 φ
  | 2 => exact mapPt_P2 φ
  | 3 => exact mapPt_P4 φ

private noncomputable def basisDiv0Q (i : Fin 3) : Div0 ℚ :=
  ⟨Finsupp.single (ptPlace (goldBasePt ℚ i.succ)) 1 - Finsupp.single (ptPlace (P0_pt ℚ)) 1, by
    change degDiv _ = 0
    simp [degDiv_single, placeDeg_ptPlace]⟩

private lemma mapDiv0Q7_basisDiv0Q (i : Fin 3) : mapDiv0Q7 (basisDiv0Q i) = basisDiv0Q7 i := by
  apply Subtype.ext
  change mapDivQ7 (Finsupp.single (ptPlace (goldBasePt ℚ i.succ)) 1 -
    Finsupp.single (ptPlace (P0_pt ℚ)) 1) =
    Finsupp.single (ptPlace (basisPtQ7 i)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1
  rw [map_sub, mapDivQ7, mapDiv_ptPlace, mapDiv_ptPlace, mapPt_P0, mapPt_goldBasePt, ptPlace_P0]
  congr 2; fin_cases i <;> rfl

private lemma goldBasePt_red_ZMod (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)] (l : Fin 4) :
    redPt_ZMod q (goldBasePt ℚ l) = goldBasePt (ZMod q) l := by
  match l with
  | 0 =>
    simpa [redPt_ZMod, goldBasePt, P0_pt] using specPt_mkPt_primitive (R := ℤ) (K := ℚ)
      (Int.castRingHom (ZMod q)) (by unfold qfPoly; norm_num : qfPoly (1 : ℤ) 0 0 = 0) (Or.inl (by simp))
  | 1 =>
    simpa [redPt_ZMod, goldBasePt, P1_pt] using specPt_mkPt_primitive (R := ℤ) (K := ℚ)
      (Int.castRingHom (ZMod q)) (by unfold qfPoly; norm_num : qfPoly (0 : ℤ) 1 0 = 0) (Or.inr (Or.inl (by simp)))
  | 2 =>
    simpa [redPt_ZMod, goldBasePt, P2_pt] using specPt_mkPt_primitive (R := ℤ) (K := ℚ)
      (Int.castRingHom (ZMod q)) (by unfold qfPoly; norm_num : qfPoly (1 : ℤ) 1 0 = 0) (Or.inl (by simp))
  | 3 =>
    simpa [redPt_ZMod, goldBasePt, P4_pt] using specPt_mkPt_primitive (R := ℤ) (K := ℚ)
      (Int.castRingHom (ZMod q)) (by unfold qfPoly; norm_num : qfPoly (1 : ℤ) 1 1 = 0) (Or.inl (by simp))

private lemma goldBasePt_ne_ZMod (q : ℕ) [Fact q.Prime] {l1 l2 : Fin 4} (h : l1 ≠ l2) :
    goldBasePt (ZMod q) l1 ≠ goldBasePt (ZMod q) l2 := by
  fin_cases l1 <;> fin_cases l2 <;> first
    | exact absurd rfl h
    | (intro heq; dsimp only [goldBasePt, P0_pt, P1_pt, P2_pt, P4_pt] at heq;
       rcases mkPt_eq_iff.mp heq with ⟨c, hc, hx, hy, hz⟩;
       simp only [mul_zero, mul_one] at hx hy hz;
       first | exact one_ne_zero hx | exact one_ne_zero hy | exact one_ne_zero hz
             | exact hc hx.symm | exact hc hy.symm | exact hc hz.symm)

private lemma RLine_lin_nonneg (a b c : ℤ) (l : Fin 4)
    (hQ : mapV 1 (algebraMap ℤ ℚ) (linFormV1 a b c) ≠ 0)
    (hvan : match l with
      | 0 => (a : ℚ) * 1 + (b : ℚ) * 0 + (c : ℚ) * 0 = 0
      | 1 => (a : ℚ) * 0 + (b : ℚ) * 1 + (c : ℚ) * 0 = 0
      | 2 => (a : ℚ) * 1 + (b : ℚ) * 1 + (c : ℚ) * 0 = 0
      | 3 => (a : ℚ) * 1 + (b : ℚ) * 1 + (c : ℚ) * 1 = 0) :
    0 ≤ divHom 1 (mapV 1 (algebraMap ℤ ℚ) (linFormV1 a b c)) hQ -
      Finsupp.single (ptPlace (goldBasePt ℚ l)) 1 := by
  intro v; dsimp only [Finsupp.sub_apply, Finsupp.zero_apply]
  by_cases hv : v = ptPlace (goldBasePt ℚ l)
  · subst hv; rw [Finsupp.single_eq_same]
    have hpos : 0 < divHom 1 (mapV 1 (algebraMap ℤ ℚ) (linFormV1 a b c)) hQ
        (ptPlace (goldBasePt ℚ l)) := by
      match l with
      | 0 =>
        dsimp only [goldBasePt]; rw [P0_pt, divHom_ptPlace_pos_iff, mapV_linFormV1,
          evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; exact hvan
      | 1 =>
        dsimp only [goldBasePt]; rw [P1_pt, divHom_ptPlace_pos_iff, mapV_linFormV1,
          evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; exact hvan
      | 2 =>
        dsimp only [goldBasePt]; rw [P2_pt, divHom_ptPlace_pos_iff, mapV_linFormV1,
          evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; exact hvan
      | 3 =>
        dsimp only [goldBasePt]; rw [P4_pt, divHom_ptPlace_pos_iff, mapV_linFormV1,
          evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; exact hvan
    omega
  · rw [Finsupp.single_eq_of_ne hv, sub_zero]; exact divHom_nonneg 1 _ _ v

private lemma not_mem_redDiv_RLine_of_eval_ne (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {L : Stage2.V 1 ℤ} (hLbar : mapV 1 (Int.castRingHom (ZMod q)) L ≠ 0)
    (hLQ : mapV 1 (algebraMap ℤ ℚ) L ≠ 0)
    (b j : Fin 4) (hjb : j ≠ b)
    (hev : match j with
      | 0 => evalV 1 (mapV 1 (Int.castRingHom (ZMod q)) L) 1 0 0 ≠ 0
      | 1 => evalV 1 (mapV 1 (Int.castRingHom (ZMod q)) L) 0 1 0 ≠ 0
      | 2 => evalV 1 (mapV 1 (Int.castRingHom (ZMod q)) L) 1 1 0 ≠ 0
      | 3 => evalV 1 (mapV 1 (Int.castRingHom (ZMod q)) L) 1 1 1 ≠ 0) :
    ptPlace (goldBasePt (ZMod q) j) ∉
      (redDiv_ZMod q (divHom 1 (mapV 1 (algebraMap ℤ ℚ) L) hLQ -
        Finsupp.single (ptPlace (goldBasePt ℚ b)) 1)).support := by
  have hred : redDiv_ZMod q (divHom 1 (mapV 1 (algebraMap ℤ ℚ) L) hLQ -
      Finsupp.single (ptPlace (goldBasePt ℚ b)) 1) =
      divHom 1 (mapV 1 (Int.castRingHom (ZMod q)) L) hLbar -
      Finsupp.single (ptPlace (goldBasePt (ZMod q) b)) 1 := by
    rw [map_sub, redDiv_ZMod, specDiv_divHom_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod q)) L hLbar,
      specDiv_ptPlace, ← goldBasePt_red_ZMod q b]; rfl
  have hne : ptPlace (goldBasePt (ZMod q) j) ≠ ptPlace (goldBasePt (ZMod q) b) :=
    fun h => goldBasePt_ne_ZMod q hjb (ptPlace_injective (ZMod q) h)
  rw [hred, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]; push Not
  by_contra hnz
  have hpos : 0 < divHom 1 (mapV 1 (Int.castRingHom (ZMod q)) L) hLbar
      (ptPlace (goldBasePt (ZMod q) j)) :=
    lt_of_le_of_ne (divHom_nonneg 1 _ _ _) (Ne.symm hnz)
  match j with
  | 0 | 1 | 2 | 3 =>
    dsimp only [goldBasePt, P0_pt, P1_pt, P2_pt, P4_pt] at hpos
    rw [divHom_ptPlace_pos_iff] at hpos; exact hev hpos

private lemma not_mem_redDiv_RLine_base (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    {L : Stage2.V 1 ℤ} (hLbar : mapV 1 (Int.castRingHom (ZMod q)) L ≠ 0)
    (hLQ : mapV 1 (algebraMap ℤ ℚ) L ≠ 0) (b : Fin 4)
    (h1 : divHom 1 (mapV 1 (Int.castRingHom (ZMod q)) L) hLbar (ptPlace (goldBasePt (ZMod q) b)) = 1) :
    ptPlace (goldBasePt (ZMod q) b) ∉
      (redDiv_ZMod q (divHom 1 (mapV 1 (algebraMap ℤ ℚ) L) hLQ -
        Finsupp.single (ptPlace (goldBasePt ℚ b)) 1)).support := by
  have hred : redDiv_ZMod q (divHom 1 (mapV 1 (algebraMap ℤ ℚ) L) hLQ -
      Finsupp.single (ptPlace (goldBasePt ℚ b)) 1) =
      divHom 1 (mapV 1 (Int.castRingHom (ZMod q)) L) hLbar -
      Finsupp.single (ptPlace (goldBasePt (ZMod q) b)) 1 := by
    rw [map_sub, redDiv_ZMod, specDiv_divHom_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod q)) L hLbar,
      specDiv_ptPlace, ← goldBasePt_red_ZMod q b]; rfl
  rw [hred, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_same, h1, sub_self]; simp

private lemma redAbs_basisDiv0Q_subset (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)] (i : Fin 3) :
    (redAbs q (basisDiv0Q i).1).support ⊆
      {ptPlace (goldBasePt (ZMod q) i.succ), ptPlace (goldBasePt (ZMod q) 0)} := by
  have hsub : (basisDiv0Q i).1 = Finsupp.single (ptPlace (goldBasePt ℚ i.succ)) 1 +
      (-Finsupp.single (ptPlace (goldBasePt ℚ 0)) 1) := by dsimp only [basisDiv0Q, goldBasePt]; abel
  rw [hsub]
  refine (support_redAbs_add_subset q _ _).trans ?_
  rw [redAbs_neg, redAbs_of_nonneg q (Finsupp.single_nonneg.mpr (by norm_num)),
    redAbs_of_nonneg q (Finsupp.single_nonneg.mpr (by norm_num))]
  have hs : ∀ l : Fin 4, redDiv_ZMod q (Finsupp.single (ptPlace (goldBasePt ℚ l)) (1 : ℤ)) =
      Finsupp.single (ptPlace (goldBasePt (ZMod q) l)) 1 := fun l => by
    rw [redDiv_ZMod, specDiv_ptPlace, ← goldBasePt_red_ZMod q l]; rfl
  rw [hs i.succ, hs 0]
  intro v hv
  rcases Finset.mem_union.mp hv with h1 | h2
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]; simp
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; simp

private lemma disj_redAbs_of_R_avoid (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)] (i : Fin 3)
    (Epos Eneg : Stage2.Div ℚ) (hEp : 0 ≤ Epos) (hEn : 0 ≤ Eneg)
    (h1p : ptPlace (goldBasePt (ZMod q) i.succ) ∉ (redDiv_ZMod q Epos).support)
    (h0p : ptPlace (goldBasePt (ZMod q) 0) ∉ (redDiv_ZMod q Epos).support)
    (h1n : ptPlace (goldBasePt (ZMod q) i.succ) ∉ (redDiv_ZMod q Eneg).support)
    (h0n : ptPlace (goldBasePt (ZMod q) 0) ∉ (redDiv_ZMod q Eneg).support) :
    Disjoint (redAbs q (Epos - Eneg)).support (redAbs q (basisDiv0Q i).1).support := by
  have hsubE : (redAbs q (Epos - Eneg)).support ⊆ (redDiv_ZMod q Epos).support ∪ (redDiv_ZMod q Eneg).support := by
    rw [sub_eq_add_neg]; refine (support_redAbs_add_subset q Epos (-Eneg)).trans ?_
    rw [redAbs_neg, redAbs_of_nonneg q hEp, redAbs_of_nonneg q hEn]
  refine Disjoint.mono hsubE (redAbs_basisDiv0Q_subset q i) ?_
  rw [Finset.disjoint_right]; intro v hv hmem
  rcases Finset.mem_insert.mp hv with rfl | hv0
  · rcases Finset.mem_union.mp hmem with h | h
    · exact h1p h
    · exact h1n h
  · rw [Finset.mem_singleton.mp hv0] at hmem
    rcases Finset.mem_union.mp hmem with h | h
    · exact h0p h
    · exact h0n h

private lemma RLineQ_not_mem_red (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (l j : Fin 4)
    (h : match l, j with
      | 0, 3 => (2 : ZMod q) ≠ 0
      | 1, 1 => (3 : ZMod q) ≠ 0
      | 1, 3 => (2 : ZMod q) ≠ 0
      | 2, 2 => (2 : ZMod q) ≠ 0
      | 3, 2 => (2 : ZMod q) ≠ 0
      | 3, 3 => (3 : ZMod q) ≠ 0
      | _, _ => True) :
    ptPlace (goldBasePt (ZMod q) j) ∉ (redDiv_ZMod q (RLineF ℚ l)).support := by
  have hQ0 : qfPoly (1 : ZMod q) 0 0 = 0 := by unfold qfPoly; ring
  have hQ1 : qfPoly (0 : ZMod q) 1 0 = 0 := by unfold qfPoly; ring
  have hQ2 : qfPoly (1 : ZMod q) 1 0 = 0 := by unfold qfPoly; ring
  have hQ4 : qfPoly (1 : ZMod q) 1 1 = 0 := by unfold qfPoly; ring
  match l, j with
  | 0, 0 =>
    exact not_mem_redDiv_RLine_base q (goldLine_ne_zero 0) (goldLine_ne_zero 0) 0
      (by have he : mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 0) = linFormV1 0 1 3 := goldLine_eq 0
          have hc : divHom 1 (mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 0)) (goldLine_ne_zero 0) =
            divHom 1 (linFormV1 0 1 3) (he ▸ goldLine_ne_zero 0) := by congr 1
          rw [hc]; exact divHom_lin_at_P0_eq_one 1 3 one_ne_zero _)
  | 0, 1 =>
    exact not_mem_redDiv_RLine_of_eval_ne q (goldLine_ne_zero 0) (goldLine_ne_zero 0) 0 1 (by decide)
      (by rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 0) = linFormV1 0 1 3 from goldLine_eq 0,
              evalV_linFormV1 _ _ _ _ _ _ hQ1]; simp)
  | 0, 2 =>
    exact not_mem_redDiv_RLine_of_eval_ne q (goldLine_ne_zero 0) (goldLine_ne_zero 0) 0 2 (by decide)
      (by rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 0) = linFormV1 0 1 3 from goldLine_eq 0,
              evalV_linFormV1 _ _ _ _ _ _ hQ2]; simp)
  | 0, 3 =>
    exact not_mem_redDiv_RLine_of_eval_ne q (goldLine_ne_zero 0) (goldLine_ne_zero 0) 0 3 (by decide)
      (by rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 0) = linFormV1 0 1 3 from goldLine_eq 0,
              evalV_linFormV1 _ _ _ _ _ _ hQ4]
          rw [show (0 : ZMod q) * 1 + 1 * 1 + 3 * 1 = 2 * 2 by ring]; exact mul_ne_zero h h)
  | 1, 0 =>
    exact not_mem_redDiv_RLine_of_eval_ne q (goldLine_ne_zero 1) (goldLine_ne_zero 1) 1 0 (by decide)
      (by rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 1) = linFormV1 1 0 (-3) from goldLine_eq 1,
              evalV_linFormV1 _ _ _ _ _ _ hQ0]; simp)
  | 1, 1 =>
    exact not_mem_redDiv_RLine_base q (goldLine_ne_zero 1) (goldLine_ne_zero 1) 1
      (by have he : mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 1) = linFormV1 1 0 (-3) := goldLine_eq 1
          have hc : divHom 1 (mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 1)) (goldLine_ne_zero 1) =
            divHom 1 (linFormV1 1 0 (-3)) (he ▸ goldLine_ne_zero 1) := by congr 1
          rw [hc]; exact divHom_lin_at_P1_eq_one 1 (-3) (neg_ne_zero.mpr h) _)
  | 1, 2 =>
    exact not_mem_redDiv_RLine_of_eval_ne q (goldLine_ne_zero 1) (goldLine_ne_zero 1) 1 2 (by decide)
      (by rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 1) = linFormV1 1 0 (-3) from goldLine_eq 1,
              evalV_linFormV1 _ _ _ _ _ _ hQ2]; simp)
  | 1, 3 =>
    exact not_mem_redDiv_RLine_of_eval_ne q (goldLine_ne_zero 1) (goldLine_ne_zero 1) 1 3 (by decide)
      (by rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 1) = linFormV1 1 0 (-3) from goldLine_eq 1,
              evalV_linFormV1 _ _ _ _ _ _ hQ4]
          rw [show (1 : ZMod q) * 1 + 0 * 1 + (-3) * 1 = -2 by ring]; exact neg_ne_zero.mpr h)
  | 2, 0 =>
    exact not_mem_redDiv_RLine_of_eval_ne q (goldLine_ne_zero 2) (goldLine_ne_zero 2) 2 0 (by decide)
      (by rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 2) = linFormV1 1 (-1) 1 from goldLine_eq 2,
              evalV_linFormV1 _ _ _ _ _ _ hQ0]; simp)
  | 2, 1 =>
    exact not_mem_redDiv_RLine_of_eval_ne q (goldLine_ne_zero 2) (goldLine_ne_zero 2) 2 1 (by decide)
      (by rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 2) = linFormV1 1 (-1) 1 from goldLine_eq 2,
              evalV_linFormV1 _ _ _ _ _ _ hQ1]; simp)
  | 2, 2 =>
    exact not_mem_redDiv_RLine_base q (goldLine_ne_zero 2) (goldLine_ne_zero 2) 2
      (by have he : mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 2) = linFormV1 1 (-1) 1 := goldLine_eq 2
          have hc : divHom 1 (mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 2)) (goldLine_ne_zero 2) =
            divHom 1 (linFormV1 1 (-1) 1) (he ▸ goldLine_ne_zero 2) := by congr 1
          rw [hc]; exact divHom_lin_at_P2_eq_one 1 1 (by rwa [show (1 : ZMod q) + 1 = 2 by ring]) _)
  | 2, 3 =>
    exact not_mem_redDiv_RLine_of_eval_ne q (goldLine_ne_zero 2) (goldLine_ne_zero 2) 2 3 (by decide)
      (by rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 2) = linFormV1 1 (-1) 1 from goldLine_eq 2,
              evalV_linFormV1 _ _ _ _ _ _ hQ4]; ring_nf; exact one_ne_zero)
  | 3, 0 =>
    exact not_mem_redDiv_RLine_of_eval_ne q (goldLine_ne_zero 3) (goldLine_ne_zero 3) 3 0 (by decide)
      (by rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 3) = linFormV1 1 1 (-2) from goldLine_eq 3,
              evalV_linFormV1 _ _ _ _ _ _ hQ0]; simp)
  | 3, 1 =>
    exact not_mem_redDiv_RLine_of_eval_ne q (goldLine_ne_zero 3) (goldLine_ne_zero 3) 3 1 (by decide)
      (by rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 3) = linFormV1 1 1 (-2) from goldLine_eq 3,
              evalV_linFormV1 _ _ _ _ _ _ hQ1]; simp)
  | 3, 2 =>
    exact not_mem_redDiv_RLine_of_eval_ne q (goldLine_ne_zero 3) (goldLine_ne_zero 3) 3 2 (by decide)
      (by rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 3) = linFormV1 1 1 (-2) from goldLine_eq 3,
              evalV_linFormV1 _ _ _ _ _ _ hQ2]
          rw [show (1 : ZMod q) * 1 + 1 * 1 + (-2) * 0 = 2 by ring]; exact h)
  | 3, 3 =>
    exact not_mem_redDiv_RLine_base q (goldLine_ne_zero 3) (goldLine_ne_zero 3) 3
      (by have he : mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 3) = linFormV1 1 1 (-(1 + 1)) := by
            rw [show mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 3) = goldLine 3 from rfl, goldLine_eq 3]; norm_num
          have hc : divHom 1 (mapV 1 (Int.castRingHom (ZMod q)) (goldLineZ 3)) (goldLine_ne_zero 3) =
            divHom 1 (linFormV1 1 1 (-(1 + 1))) (he ▸ goldLine_ne_zero 3) := by congr 1
          rw [hc]; exact divHom_lin_at_P4_eq_one 1 1 (by rwa [show (2 : ZMod q) * 1 + 1 = 3 by ring]) _)

private lemma disjoint_basisDiv0Q_WBasisQ (i k : Fin 3) :
    Disjoint (basisDiv0Q i).1.support (WBasisQ k).1.support := by
  have := prime5_fact
  have := zmod5_13_fact
  refine (disjoint_of_disjoint_redAbs 5 (disj_redAbs_of_R_avoid 5 i (RLineF ℚ 0) (RLineF ℚ k.succ)
    (RLineF_nonneg 0) (RLineF_nonneg k.succ)
    (RLineQ_not_mem_red 5 0 i.succ ?_)
    (RLineQ_not_mem_red 5 0 0 trivial)
    (RLineQ_not_mem_red 5 k.succ i.succ ?_)
    (RLineQ_not_mem_red 5 k.succ 0 ?_))).symm
  · fin_cases i <;> first | exact trivial | exact zmod5_2_ne
  · fin_cases k <;> fin_cases i <;> first | exact trivial | exact zmod5_2_ne | exact zmod5_3_ne
  · fin_cases k <;> exact trivial

/-! ## Section 1: Away-From-7 Heights for `(basisDiv0Q i, WBasisQ k)` -/

/-- Exact away-from-7 intersection numbers at `q = 2` and `q = 3` for `(P_i - P_0, WBasisQ k)`. -/
def inter2_W (i k : Fin 3) : ℤ :=
  (![![0, 0, 0], ![0, -1, -1], ![1, 2, 2]] : Fin 3 → Fin 3 → ℤ) i k

def inter3_W (i k : Fin 3) : ℤ :=
  (![![-1, 0, 0], ![0, 0, 0], ![0, 0, -1]] : Fin 3 → Fin 3 → ℤ) i k

private lemma not_mem_redPts13_RLine_ne (l j : Fin 4) (hjl : j ≠ l) (x y z : k13)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQk : qfPoly x y z = 0)
    (hL_k : evalV 1 (goldLine (R := k13) l) x y z = 0)
    (hP_red : mkPt x y z hne hQk = goldBasePt k13 j) : False := by
  have h13_ne : ∀ n : ℤ, ¬ ((13 : ℤ) ∣ n) → (n : k13) ≠ 0 := fun n hnd h0 => by
    have hz : (n : ZMod 13) = 0 := (ZMod.castHom (dvd_refl 13) k13).injective (by simpa [map_intCast] using h0)
    exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd n 13).mp hz)
  have hcoord : ∃ u : k13, u ≠ 0 ∧ match j with
      | 0 => x = u ∧ y = 0 ∧ z = 0
      | 1 => x = 0 ∧ y = u ∧ z = 0
      | 2 => x = u ∧ y = u ∧ z = 0
      | 3 => x = u ∧ y = u ∧ z = u := by
    match j with
    | 0 => rcases mkPt_eq_iff.mp (show _ = P0_pt k13 from hP_red) with ⟨u, hu, hx, hy, hz⟩; exact ⟨u, hu, by simpa using hx, by simpa using hy, by simpa using hz⟩
    | 1 => rcases mkPt_eq_iff.mp (show _ = P1_pt k13 from hP_red) with ⟨u, hu, hx, hy, hz⟩; exact ⟨u, hu, by simpa using hx, by simpa using hy, by simpa using hz⟩
    | 2 => rcases mkPt_eq_iff.mp (show _ = P2_pt k13 from hP_red) with ⟨u, hu, hx, hy, hz⟩; exact ⟨u, hu, by simpa using hx, by simpa using hy, by simpa using hz⟩
    | 3 => rcases mkPt_eq_iff.mp (show _ = P4_pt k13 from hP_red) with ⟨u, hu, hx, hy, hz⟩; exact ⟨u, hu, by simpa using hx, by simpa using hy, by simpa using hz⟩
  rcases hcoord with ⟨u, hu, hc⟩
  match l, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact hjl rfl
  | 0, 1 => rw [goldLine_eq 0, evalV_linFormV1 _ _ _ _ _ _ hQk, hc.1, hc.2.1, hc.2.2] at hL_k; exact hu (by linear_combination hL_k)
  | 0, 2 => rw [goldLine_eq 0, evalV_linFormV1 _ _ _ _ _ _ hQk, hc.1, hc.2.1, hc.2.2] at hL_k; exact hu (by linear_combination hL_k)
  | 0, 3 => rw [goldLine_eq 0, evalV_linFormV1 _ _ _ _ _ _ hQk, hc.1, hc.2.1, hc.2.2] at hL_k; exact mul_ne_zero (h13_ne 4 (by decide)) hu (by push_cast; linear_combination hL_k)
  | 1, 0 => rw [goldLine_eq 1, evalV_linFormV1 _ _ _ _ _ _ hQk, hc.1, hc.2.1, hc.2.2] at hL_k; exact hu (by linear_combination hL_k)
  | 1, 2 => rw [goldLine_eq 1, evalV_linFormV1 _ _ _ _ _ _ hQk, hc.1, hc.2.1, hc.2.2] at hL_k; exact hu (by linear_combination hL_k)
  | 1, 3 => rw [goldLine_eq 1, evalV_linFormV1 _ _ _ _ _ _ hQk, hc.1, hc.2.1, hc.2.2] at hL_k; exact mul_ne_zero (h13_ne (-2) (by decide)) hu (by push_cast; linear_combination hL_k)
  | 2, 0 => rw [goldLine_eq 2, evalV_linFormV1 _ _ _ _ _ _ hQk, hc.1, hc.2.1, hc.2.2] at hL_k; exact hu (by linear_combination hL_k)
  | 2, 1 => rw [goldLine_eq 2, evalV_linFormV1 _ _ _ _ _ _ hQk, hc.1, hc.2.1, hc.2.2] at hL_k; exact hu (by linear_combination -hL_k)
  | 2, 3 => rw [goldLine_eq 2, evalV_linFormV1 _ _ _ _ _ _ hQk, hc.1, hc.2.1, hc.2.2] at hL_k; exact hu (by linear_combination hL_k)
  | 3, 0 => rw [goldLine_eq 3, evalV_linFormV1 _ _ _ _ _ _ hQk, hc.1, hc.2.1, hc.2.2] at hL_k; exact hu (by linear_combination hL_k)
  | 3, 1 => rw [goldLine_eq 3, evalV_linFormV1 _ _ _ _ _ _ hQk, hc.1, hc.2.1, hc.2.2] at hL_k; exact hu (by linear_combination hL_k)
  | 3, 2 => rw [goldLine_eq 3, evalV_linFormV1 _ _ _ _ _ _ hQk, hc.1, hc.2.1, hc.2.2] at hL_k; exact mul_ne_zero (h13_ne 2 (by decide)) hu (by push_cast; linear_combination hL_k)

private lemma not_mem_redPts13_RLine (l j : Fin 4) :
    redPt13 (mapPt (Rat.castHom Qbar) (goldBasePt ℚ j)) ∉ redPts13 (RLineF ℚ l) := by
  intro hmem
  rw [redPts13_of_nonneg (RLineF_nonneg l)] at hmem
  rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
  have hv_pos : 0 < mapDiv (Rat.castHom Qbar) (RLineF ℚ l) v :=
    lt_of_le_of_ne (mapDiv_nonneg (Rat.castHom Qbar) (RLineF_nonneg l) v)
      (Ne.symm (Finsupp.mem_support_iff.mp hv))
  obtain ⟨P, hP⟩ := Stage3.exists_ptPlace_of_isAlgClosed v
  have hP_red : redPt13 P = redPt13 (mapPt (Rat.castHom Qbar) (goldBasePt ℚ j)) := by
    rw [← hP, ptOfPlaceQbar_ptPlace] at hveq; exact hveq
  have hRbar : mapDiv (Rat.castHom Qbar) (RLineF ℚ l) = RLineF Qbar l := by
    have hm : mapV 1 (Rat.castHom Qbar) (goldLine (R := ℚ) l) = goldLine (R := Qbar) l := by
      ext t; simp [goldLine, mapV]
    simp only [RLineF, map_sub, mapDiv_divHom, mapDiv_ptPlace, mapPt_goldBasePt]
    exact congrArg (· - _) (divHom_congr_eq 1 hm _ _)
  have hP_pos : 0 < RLineF Qbar l (ptPlace P) := by rwa [hRbar, ← hP] at hv_pos
  have hL_pos : 0 < divHom 1 (goldLine (R := Qbar) l) (goldLine_ne_zero l) (ptPlace P) := by
    dsimp only [RLineF] at hP_pos
    have h1 : (Finsupp.single (ptPlace (goldBasePt Qbar l)) (1 : ℤ)) (ptPlace P) ≥ 0 :=
      Finsupp.single_nonneg.mpr (by norm_num) _
    simp only [Finsupp.sub_apply] at hP_pos; omega
  have hred_j : redPt13 (mapPt (Rat.castHom Qbar) (goldBasePt ℚ j)) = goldBasePt k13 j := by
    rw [mapPt_goldBasePt]
    match j with
    | 0 => simpa [goldBasePt, P0_pt, map_one, map_zero] using redPt13_mkPt_primitive (x := (1 : O13)) (y := 0) (z := 0) (by unfold qfPoly; ring) (Or.inl (by simp)) (hneK := Or.inl (by simp)) (hQK := by unfold qfPoly; simp)
    | 1 => simpa [goldBasePt, P1_pt, map_one, map_zero] using redPt13_mkPt_primitive (x := (0 : O13)) (y := 1) (z := 0) (by unfold qfPoly; ring) (Or.inr (Or.inl (by simp))) (hneK := Or.inr (Or.inl (by simp))) (hQK := by unfold qfPoly; simp)
    | 2 => simpa [goldBasePt, P2_pt, map_one, map_zero] using redPt13_mkPt_primitive (x := (1 : O13)) (y := 1) (z := 0) (by unfold qfPoly; ring) (Or.inl (by simp)) (hneK := Or.inl (by simp)) (hQK := by unfold qfPoly; simp)
    | 3 => simpa [goldBasePt, P4_pt, map_one, map_zero] using redPt13_mkPt_primitive (x := (1 : O13)) (y := 1) (z := 1) (by unfold qfPoly; ring) (Or.inl (by simp)) (hneK := Or.inl (by simp)) (hQK := by unfold qfPoly; simp; norm_num)
  rw [hred_j] at hP_red
  obtain ⟨xO, yO, zO, hQO, hprimO, hP_mk⟩ := exists_primitive_pt_O13 P
  have hredP : redPt13 P = mkPt (ψ13 xO) (ψ13 yO) (ψ13 zO) hprimO
      (by simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ψ13 hQO) := by
    rw [hP_mk]; exact redPt13_mkPt_primitive hQO hprimO
  rw [hredP] at hP_red
  have hL_O : evalV 1 (goldLine (R := O13) l) xO yO zO = 0 := by
    rw [hP_mk, divHom_ptPlace_pos_iff] at hL_pos
    have h1 : O13.subtype (evalV 1 (goldLine (R := O13) l) xO yO zO) = 0 := by
      rw [mapV_evalV 1 O13.subtype]
      have hm : mapV 1 O13.subtype (goldLine (R := O13) l) = goldLine (R := Qbar) l := by
        ext t; simp [goldLine, mapV]
      rw [hm]; exact hL_pos
    exact IsFractionRing.injective O13 Qbar (h1.trans (map_zero _).symm)
  have hL_k : evalV 1 (goldLine (R := k13) l) (ψ13 xO) (ψ13 yO) (ψ13 zO) = 0 := by
    have h1 := congrArg ψ13 hL_O
    rw [mapV_evalV 1 ψ13, map_zero] at h1
    have hm : mapV 1 ψ13 (goldLine (R := O13) l) = goldLine (R := k13) l := by
      ext t; simp [goldLine, mapV]
    rwa [hm] at h1
  have hQk : qfPoly (ψ13 xO) (ψ13 yO) (ψ13 zO) = 0 := by
    simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg ψ13 hQO
  have h13_ne : ∀ n : ℤ, ¬ ((13 : ℤ) ∣ n) → (n : k13) ≠ 0 := fun n hnd h0 => by
    have hz : (n : ZMod 13) = 0 := (ZMod.castHom (dvd_refl 13) k13).injective (by simpa [map_intCast] using h0)
    exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd n 13).mp hz)
  by_cases hjl : j = l
  · subst hjl
    have hP_ne_base : P ≠ goldBasePt Qbar j := by
      intro heq; subst heq
      have h1 : divHom 1 (goldLine (R := Qbar) j) (goldLine_ne_zero j) (ptPlace (goldBasePt Qbar j)) = 1 := by
        match j with
        | 0 =>
          have he : goldLine (R := Qbar) 0 = linFormV1 0 1 3 := goldLine_eq 0
          rw [divHom_congr_eq 1 he _ (he ▸ goldLine_ne_zero 0)]; exact divHom_lin_at_P0_eq_one 1 3 one_ne_zero _
        | 1 =>
          have he : goldLine (R := Qbar) 1 = linFormV1 1 0 (-3) := goldLine_eq 1
          rw [divHom_congr_eq 1 he _ (he ▸ goldLine_ne_zero 1)]; exact divHom_lin_at_P1_eq_one 1 (-3) (by norm_num) _
        | 2 =>
          have he : goldLine (R := Qbar) 2 = linFormV1 1 (-1) 1 := goldLine_eq 2
          rw [divHom_congr_eq 1 he _ (he ▸ goldLine_ne_zero 2)]; exact divHom_lin_at_P2_eq_one 1 1 (by norm_num) _
        | 3 =>
          have he : goldLine (R := Qbar) 3 = linFormV1 1 1 (-(1 + 1)) := by rw [goldLine_eq 3]; norm_num
          rw [divHom_congr_eq 1 he _ (he ▸ goldLine_ne_zero 3)]; exact divHom_lin_at_P4_eq_one 1 1 (by norm_num) _
      dsimp only [RLineF] at hP_pos; rw [Finsupp.sub_apply, Finsupp.single_eq_same, h1, sub_self] at hP_pos
      exact lt_irrefl 0 hP_pos
    match j with
    | 0 =>
      rcases mkPt_eq_iff.mp (show _ = P0_pt k13 from hP_red) with ⟨u, hu, hux, huy, huz⟩
      rw [goldLine_eq 0, evalV_linFormV1 _ _ _ _ _ _ hQO] at hL_O
      have hyO : yO = -3 * zO := by linear_combination hL_O
      have hzO_ne : zO ≠ 0 := fun hz0 => hP_ne_base (by
        rw [hP_mk, goldBasePt, P0_pt, mkPt_eq_iff]
        have hy0 : yO = 0 := by rw [hyO, hz0, mul_zero]
        have hx0 : ((xO : Qbar)) ≠ 0 := fun h => by
          have hxO0 : xO = 0 := IsFractionRing.injective O13 Qbar (h.trans (map_zero _).symm)
          rcases hprimO with hx | hy | hz
          · exact hx (by rw [hxO0, map_zero])
          · exact hy (by rw [hy0, map_zero])
          · exact hz (by rw [hz0, map_zero])
        exact ⟨(xO : Qbar), hx0, by simp, by simp [hy0], by simp [hz0]⟩)
      rw [hyO] at hQO
      have hcub := (mul_eq_zero.mp (show zO * (xO ^ 3 - 12 * xO ^ 2 * zO - 32 * xO * zO ^ 2 + 19 * zO ^ 3) = 0 by
        unfold qfPoly at hQO; linear_combination hQO)).resolve_left hzO_ne
      have hcub_k := congrArg ψ13 hcub
      simp only [mul_one, mul_zero] at hux huy huz
      simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat, hux, huz,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero, add_zero] at hcub_k
      exact pow_ne_zero 3 hu hcub_k
    | 1 =>
      rcases mkPt_eq_iff.mp (show _ = P1_pt k13 from hP_red) with ⟨u, hu, hux, huy, huz⟩
      rw [goldLine_eq 1, evalV_linFormV1 _ _ _ _ _ _ hQO] at hL_O
      have hxO : xO = 3 * zO := by linear_combination hL_O
      have hzO_ne : zO ≠ 0 := fun hz0 => hP_ne_base (by
        rw [hP_mk, goldBasePt, P1_pt, mkPt_eq_iff]
        have hx0 : xO = 0 := by rw [hxO, hz0, mul_zero]
        have hy0 : ((yO : Qbar)) ≠ 0 := fun h => by
          have hyO0 : yO = 0 := IsFractionRing.injective O13 Qbar (h.trans (map_zero _).symm)
          rcases hprimO with hx | hy | hz
          · exact hx (by rw [hx0, map_zero])
          · exact hy (by rw [hyO0, map_zero])
          · exact hz (by rw [hz0, map_zero])
        exact ⟨(yO : Qbar), hy0, by simp [hx0], by simp, by simp [hz0]⟩)
      rw [hxO] at hQO
      have hcub := (mul_eq_zero.mp (show zO * (3 * yO ^ 3 - 8 * yO ^ 2 * zO + 3 * yO * zO ^ 2 + 4 * zO ^ 3) = 0 by
        unfold qfPoly at hQO; linear_combination hQO)).resolve_left hzO_ne
      have hcub_k := congrArg ψ13 hcub
      simp only [mul_one, mul_zero] at hux huy huz
      simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat, huy, huz,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero, add_zero] at hcub_k
      exact mul_ne_zero (h13_ne 3 (by decide)) (pow_ne_zero 3 hu) (by simpa using hcub_k)
    | 2 =>
      rcases mkPt_eq_iff.mp (show _ = P2_pt k13 from hP_red) with ⟨u, hu, hux, huy, huz⟩
      rw [goldLine_eq 2, evalV_linFormV1 _ _ _ _ _ _ hQO] at hL_O
      have hxO : xO = yO - zO := by linear_combination hL_O
      have hzO_ne : zO ≠ 0 := fun hz0 => hP_ne_base (by
        rw [hP_mk, goldBasePt, P2_pt, mkPt_eq_iff]
        have hxy : xO = yO := by rw [hxO, hz0, sub_zero]
        have hy0 : ((yO : Qbar)) ≠ 0 := fun h => by
          have hyO0 : yO = 0 := IsFractionRing.injective O13 Qbar (h.trans (map_zero _).symm)
          rcases hprimO with hx | hy | hz
          · exact hx (by rw [hxy, hyO0, map_zero])
          · exact hy (by rw [hyO0, map_zero])
          · exact hz (by rw [hz0, map_zero])
        exact ⟨(yO : Qbar), hy0, by simp [hxy], by simp, by simp [hz0]⟩)
      rw [hxO] at hQO
      have hcub := (mul_eq_zero.mp (show zO * (2 * yO ^ 3 - 4 * yO ^ 2 * zO + 5 * yO * zO ^ 2 - 4 * zO ^ 3) = 0 by
        unfold qfPoly at hQO; linear_combination hQO)).resolve_left hzO_ne
      have hcub_k := congrArg ψ13 hcub
      simp only [mul_one, mul_zero] at hux huy huz
      simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat, huy, huz,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero, add_zero] at hcub_k
      exact mul_ne_zero (h13_ne 2 (by decide)) (pow_ne_zero 3 hu) (by simpa using hcub_k)
    | 3 =>
      rcases mkPt_eq_iff.mp (show _ = P4_pt k13 from hP_red) with ⟨u, hu, hux, huy, huz⟩
      rw [goldLine_eq 3, evalV_linFormV1 _ _ _ _ _ _ hQO] at hL_O
      have hxO : xO = 2 * zO - yO := by linear_combination hL_O
      have hyz_ne : yO - zO ≠ 0 := fun hyz0 => hP_ne_base (by
        rw [hP_mk, goldBasePt, P4_pt, mkPt_eq_iff]
        have hyz : yO = zO := sub_eq_zero.mp hyz0
        have hxz : xO = zO := by rw [hxO, hyz]; ring
        have hz0 : ((zO : Qbar)) ≠ 0 := fun h => by
          have hzO0 : zO = 0 := IsFractionRing.injective O13 Qbar (h.trans (map_zero _).symm)
          rcases hprimO with hx | hy | hz
          · exact hx (by rw [hxz, hzO0, map_zero])
          · exact hy (by rw [hyz, hzO0, map_zero])
          · exact hz (by rw [hzO0, map_zero])
        exact ⟨(zO : Qbar), hz0, by simp [hxz], by simp [hyz], by simp⟩)
      rw [hxO] at hQO
      have hcub := (mul_eq_zero.mp (show (yO - zO) * (-2 * yO ^ 3 + 3 * yO ^ 2 * zO + yO * zO ^ 2 + zO ^ 3) = 0 by
        unfold qfPoly at hQO; linear_combination hQO)).resolve_left hyz_ne
      have hcub_k := congrArg ψ13 hcub
      simp only [mul_one] at hux huy huz
      simp only [map_add, map_neg, map_mul, map_pow, map_zero, map_ofNat, huy, huz] at hcub_k
      exact mul_ne_zero (h13_ne 3 (by decide)) (pow_ne_zero 3 hu) (by push_cast; linear_combination hcub_k)
  · exact not_mem_redPts13_RLine_ne l j hjl (ψ13 xO) (ψ13 yO) (ψ13 zO) hprimO hQk hL_k hP_red

private lemma inter13_basis_WBasis (i k : Fin 3) :
    inter13 (basisDiv0Q i) (WBasisQ k) = 0 := by
  have hsm : SmoothAt13 (basisDiv0Q i).1 := by
    intro hmem
    rcases Finset.mem_union.mp (redPts13_sub_subset _ _ hmem) with h1 | h2
    · exact smoothAt13_ratPt (goldBasePt ℚ i.succ) h1
    · exact smoothAt13_ratPt (P0_pt ℚ) h2
  refine inter13_eq_zero_of_disjRed13 hsm ?_
  rw [DisjRed13]
  have hsubL : redPts13 (basisDiv0Q i).1 ⊆
      {redPt13 (mapPt (Rat.castHom Qbar) (goldBasePt ℚ i.succ)),
       redPt13 (mapPt (Rat.castHom Qbar) (goldBasePt ℚ 0))} := by
    refine (redPts13_sub_subset _ _).trans ?_
    intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
    · rw [redPts13_of_nonneg (Finsupp.single_nonneg.mpr (by norm_num)), mapDiv_ptPlace] at h1
      have hs : (Finsupp.single (ptPlace (mapPt (Rat.castHom Qbar) (goldBasePt ℚ i.succ))) (1 : ℤ)).support =
          {ptPlace (mapPt (Rat.castHom Qbar) (goldBasePt ℚ i.succ))} := by ext u; simp
      rw [hs, Finset.image_singleton, Finset.mem_singleton, ptOfPlaceQbar_ptPlace] at h1; rw [h1]; simp
    · rw [redPts13_of_nonneg (Finsupp.single_nonneg.mpr (by norm_num)), mapDiv_ptPlace] at h2
      have hs : (Finsupp.single (ptPlace (mapPt (Rat.castHom Qbar) (P0_pt ℚ))) (1 : ℤ)).support =
          {ptPlace (mapPt (Rat.castHom Qbar) (P0_pt ℚ))} := by ext u; simp
      rw [hs, Finset.image_singleton, Finset.mem_singleton, ptOfPlaceQbar_ptPlace] at h2; rw [h2]; simp [goldBasePt]
  refine Disjoint.mono hsubL (redPts13_sub_subset _ _) ?_
  rw [Finset.disjoint_left]; intro x hx hmem
  rcases Finset.mem_insert.mp hx with rfl | hx0
  · rcases Finset.mem_union.mp hmem with h | h
    · exact not_mem_redPts13_RLine 0 i.succ h
    · exact not_mem_redPts13_RLine k.succ i.succ h
  · rw [Finset.mem_singleton.mp hx0] at hmem
    rcases Finset.mem_union.mp hmem with h | h
    · exact not_mem_redPts13_RLine 0 0 h
    · exact not_mem_redPts13_RLine k.succ 0 h

private lemma ordAt_P0_lin_x (b c : ℚ) :
    (infEmb ℚ .P0 (toFuncField 1 (linFormV1 1 b c))).order = -2 := by
  rw [infEmb_linFormV1, map_one, one_mul, add_assoc]
  have h1 := infAlpha_order_P0 ℚ
  have hbT : HahnSeries.C b * laurentTInv ℚ = HahnSeries.single (-1) b := by
    rw [HahnSeries.C_apply, laurentTInv, HahnSeries.single_mul_single, zero_add, mul_one]
  have hlt : ∀ j < (-2 : ℤ), (infAlpha ℚ .P0 + (HahnSeries.C b * laurentTInv ℚ + HahnSeries.C c)).coeff j = 0 := fun j hj => by
    rw [hbT, HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order (by rwa [h1]), zero_add,
      HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_single]
    simp [show j ≠ -1 by omega, show j ≠ 0 by omega]
  have hc : (infAlpha ℚ .P0 + (HahnSeries.C b * laurentTInv ℚ + HahnSeries.C c)).coeff (-2) = 1 := by
    have hbc : (HahnSeries.C b * laurentTInv ℚ + HahnSeries.C c).coeff (-2) = 0 := by
      rw [hbT, HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_single]
      simp
    rw [HahnSeries.coeff_add, hbc, add_zero]
    have h10 := (infEmb_mon_order_P0 ℚ 1 0).2
    simpa using h10
  exact laurent_order_eq (by rw [hc]; exact one_ne_zero) hlt

private lemma normRes_inf_div_of_ord_eq {p : InfPlace} {u1 u2 : (QfFuncField ℚ)ˣ}
    {g : ℤ} {c1 c2 : ℚ} (hc2 : c2 ≠ 0)
    (h1 : (infEmb ℚ p u1.val).order = g ∧ (infEmb ℚ p u1.val).coeff g = c1)
    (h2 : (infEmb ℚ p u2.val).order = g ∧ (infEmb ℚ p u2.val).coeff g = c2) :
    normRes (Stage2.Place.inf p) (u1 / u2 : (QfFuncField ℚ)ˣ).val = c1 / c2 := by
  have hne2 : infEmb ℚ p u2.val ≠ 0 := fun h0 => hc2 (by rw [← h2.2, h0, HahnSeries.coeff_zero])
  have hmul : infEmb ℚ p u2.val * infEmb ℚ p (u1.val / u2.val) = infEmb ℚ p u1.val := by
    rw [← map_mul, mul_div_cancel₀ _ u2.ne_zero]
  have hord : (infEmb ℚ p (u1.val / u2.val)).order = 0 := by
    have hne_q : infEmb ℚ p (u1.val / u2.val) ≠ 0 := fun h0 =>
      div_ne_zero u1.ne_zero u2.ne_zero ((infEmb_injective ℚ p) (h0.trans (map_zero _).symm))
    have ho := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul hne2 hne_q, h1.1, h2.1] at ho; omega
  have hcoeff := congrArg (fun s : LaurentSeries ℚ => s.coeff g) hmul
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single (g, 0)] at hcoeff
  · rw [h1.2, h2.2] at hcoeff
    simp only [normRes, Units.val_div_eq_div_val]
    exact eq_div_of_mul_eq hc2 (mul_comm c2 _ ▸ hcoeff)
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = g := (Finset.mem_antidiagonal.mp hab).2.2
    by_cases ha : a < g
    · have ha0 : (infEmb ℚ p u2.val).coeff a = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by rwa [h2.1])
      rw [ha0, zero_mul]
    · have hb : b < 0 := by by_contra hge; push Not at hge; exact hne (Prod.ext (by omega) (by omega))
      have hb0 : (infEmb ℚ p (u1.val / u2.val)).coeff b = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by rwa [hord])
      rw [hb0, mul_zero]
  · intro hnot
    have h0 : (infEmb ℚ p (u1.val / u2.val)).coeff 0 = 0 := by
      by_contra hnz
      exact hnot (Finset.mem_antidiagonal.mpr ⟨Function.mem_support.mpr (by rw [h2.2]; exact hc2),
        Function.mem_support.mpr hnz, add_zero g⟩)
    rw [h0, mul_zero]

private lemma ordAt_P4_M4_sub_3 (hM4 : goldLine (R := ℚ) 3 ≠ 0)
    (hXmY : linFormV1 (1 : ℚ) (-1) 0 ≠ 0) :
    let q := (toFuncFieldUnit 1 (goldLine 3) hM4 / toFuncFieldUnit 1 (linFormV1 1 (-1) 0) hXmY).val
    ∃ hq3_ne : q - 3 ≠ 0,
      0 < ordAt (ptPlace (P4_pt ℚ)) (Units.mk0 (q - 3) hq3_ne) := by
  intro q
  have hQ4 : qfPoly (1 : ℚ) 1 1 = 0 := by unfold qfPoly; ring
  let w4 := affPtSpectrum (1 : ℚ) 1 hQ4
  have hP4 : ptPlace (P4_pt ℚ) = Stage2.Place.fin w4 := ptPlace_mkAffPt 1 1 hQ4
  rw [hP4]
  set fM4 := toAffFunc 1 (goldLine (R := ℚ) 3)
  set fXmY := toAffFunc 1 (linFormV1 (1 : ℚ) (-1) 0)
  have hfM4 : fM4 = (affX ℚ - 1) + (affY ℚ - 1) := by
    apply affToFuncField_injective ℚ
    change toFuncField 1 (goldLine (R := ℚ) 3) = _
    rw [goldLine_eq 3, toFuncField_eq_evalV, mapV_linFormV1,
      evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affXK_affYK ℚ)]
    simp only [map_add, map_sub, map_one, map_neg, map_ofNat]
    change _ = (affXK ℚ - 1) + (affYK ℚ - 1); ring
  have hfXmY : fXmY = (affX ℚ - 1) - (affY ℚ - 1) := by
    apply affToFuncField_injective ℚ
    change toFuncField 1 (linFormV1 (1 : ℚ) (-1) 0) = _
    rw [toFuncField_eq_evalV, mapV_linFormV1,
      evalV_linFormV1 _ _ _ _ _ _ (qfPoly_affXK_affYK ℚ)]
    simp only [map_sub, map_one, map_neg, map_zero]
    change _ = (affXK ℚ - 1) - (affYK ℚ - 1); ring
  have hdiff : q - 3 =
      affToFuncField ℚ (2 * (2 * (affY ℚ - 1) - (affX ℚ - 1))) /
      affToFuncField ℚ fXmY := by
    have hf_ne : affToFuncField ℚ fXmY ≠ 0 := (toFuncFieldUnit 1 _ hXmY).ne_zero
    change affToFuncField ℚ fM4 / affToFuncField ℚ fXmY - 3 = _
    rw [sub_eq_iff_eq_add, div_eq_iff hf_ne, add_mul, div_mul_cancel₀ _ hf_ne,
      ← map_ofNat (affToFuncField ℚ) 3, ← map_mul, ← map_add]
    congr 1; rw [hfM4, hfXmY]; ring
  have hnum_ne : 2 * (2 * (affY ℚ - 1) - (affX ℚ - 1)) ≠ 0 := fun h0 => by
    have hev := congrArg (evAffPt (1 : ℚ) 0 (by unfold qfPoly; ring)) h0
    simp only [map_mul, map_sub, map_ofNat, map_one, map_zero, evAffPt_affX, evAffPt_affY] at hev
    norm_num at hev
  have hden_ne : fXmY ≠ 0 := fun h0 => hXmY (toAffFunc_injective 1 (h0.trans (map_zero _).symm))
  have hnum_ff : affToFuncField ℚ (2 * (2 * (affY ℚ - 1) - (affX ℚ - 1))) ≠ 0 :=
    fun h0 => hnum_ne (affToFuncField_injective ℚ (h0.trans (map_zero _).symm))
  have hden_ff : affToFuncField ℚ fXmY ≠ 0 :=
    fun h0 => hden_ne (affToFuncField_injective ℚ (h0.trans (map_zero _).symm))
  have hq3_ne : q - 3 ≠ 0 := by rw [hdiff]; exact div_ne_zero hnum_ff hden_ff
  refine ⟨hq3_ne, ?_⟩
  have hu : Units.mk0 (q - 3) hq3_ne =
      Units.mk0 (algebraMap (QfAffRing ℚ) (QfFuncField ℚ) (2 * (2 * (affY ℚ - 1) - (affX ℚ - 1)))) hnum_ff /
      Units.mk0 (algebraMap (QfAffRing ℚ) (QfFuncField ℚ) fXmY) hden_ff := by ext; exact hdiff
  rw [hu, ordAt_div, ordAt_fin_algebraMap w4 hnum_ne, ordAt_fin_algebraMap w4 hden_ne]
  have hden1 : (multiplicity w4.asIdeal (Ideal.span ({fXmY} : Set (QfAffRing ℚ))) : ℤ) = 1 := by
    have h1 := divHom_lin_at_P4_eq_one (F := ℚ) 1 (-1) (by norm_num) (by simpa using hXmY)
    rw [hP4] at h1
    simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply,
      H_Z_apply_fin, smul_zero, add_zero] at h1
    have hu' : toFuncFieldUnit 1 (linFormV1 (1 : ℚ) (-1) (-(1 + -1))) (by simpa using hXmY) =
        Units.mk0 (algebraMap (QfAffRing ℚ) (QfFuncField ℚ) fXmY) hden_ff := by
      ext; change toFuncField 1 (linFormV1 (1 : ℚ) (-1) (-(1 + -1))) = toFuncField 1 (linFormV1 1 (-1) 0); norm_num
    rw [hu', ordAt_fin_algebraMap w4 hden_ne] at h1; exact h1
  have hnum2 : 2 ≤ multiplicity w4.asIdeal (Ideal.span ({2 * (2 * (affY ℚ - 1) - (affX ℚ - 1))} : Set (QfAffRing ℚ))) := by
    have hmem2 := Ideal.mul_mem_left _ (2 : QfAffRing ℚ) (w4_ideal_span_and_tan (F := ℚ)).2
    have hfm := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w4.ne_bot w4.isPrime)
      (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hnum_ne)
    exact hfm.le_multiplicity_of_pow_dvd (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem2)))
  omega

private lemma normRes_eq_three_of_sub_ord_pos {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (hv : placeDeg v = 1) (h3F : (3 : F) ≠ 0)
    (q : QfFuncField F) (hq3_ne : q - 3 ≠ 0)
    (hord_pos : 0 < ordAt v (Units.mk0 (q - 3) hq3_ne)) :
    normRes v q = 3 := by
  have h3_ne : algebraMap F (QfFuncField F) 3 ≠ 0 := fun h0 =>
    h3F ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))
  have hord_c : ordAt v (Units.mk0 (algebraMap F (QfFuncField F) 3) h3_ne) = 0 := ordAt_const v h3F
  have hadd := (normRes_add_of_ord_pos v hord_c hord_pos).2.2
  have hq_eq : q = (Units.mk0 (algebraMap F (QfFuncField F) 3) h3_ne).val +
      (Units.mk0 (q - 3) hq3_ne).val := by
    rw [Units.val_mk0, Units.val_mk0, map_ofNat, add_comm, sub_add_cancel]
  rw [hq_eq, hadd, Units.val_mk0, normRes_const, hv, pow_one]

private lemma normRes_P4_M4_div_XmY (hM4 : goldLine (R := ℚ) 3 ≠ 0)
    (hXmY : linFormV1 (1 : ℚ) (-1) 0 ≠ 0) :
    normRes (ptPlace (P4_pt ℚ))
      (toFuncFieldUnit 1 (goldLine 3) hM4 / toFuncFieldUnit 1 (linFormV1 1 (-1) 0) hXmY).val = 3 := by
  obtain ⟨hq3_ne, hord_pos⟩ := ordAt_P4_M4_sub_3 hM4 hXmY
  exact normRes_eq_three_of_sub_ord_pos (ptPlace (P4_pt ℚ)) (placeDeg_ptPlace _) (by norm_num) _ hq3_ne hord_pos

private lemma evalDiv_basisDiv0Q_of_normRes (i : Fin 3) (f : (QfFuncField ℚ)ˣ) (v1 v0 : ℚ)
    (ho1 : ordAt (ptPlace (goldBasePt ℚ i.succ)) f = 0)
    (ho0 : ordAt (ptPlace (P0_pt ℚ)) f = 0)
    (hv1 : normRes (ptPlace (goldBasePt ℚ i.succ)) f.val = v1)
    (hv0 : normRes (ptPlace (P0_pt ℚ)) f.val = v0) :
    evalDiv f (basisDiv0Q i).1 = v1 / v0 := by
  change evalDiv f (Finsupp.single (ptPlace (goldBasePt ℚ i.succ)) 1 -
    Finsupp.single (ptPlace (P0_pt ℚ)) 1) = v1 / v0
  rw [sub_eq_add_neg,
    evalDiv_add f
      (fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact ho1)
      (fun v hv => by rw [Finsupp.support_neg] at hv; rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact ho0),
    show -(Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ)) =
      (-1 : ℤ) • Finsupp.single (ptPlace (P0_pt ℚ)) 1 by simp,
    evalDiv_zsmul f (-1) (fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; exact ho0),
    evalDiv_single, evalDiv_single]
  simp only [zpow_one, zpow_neg_one, hv1, hv0, div_eq_mul_inv]

/-- Shared `Y / L0` mover data at `q = 2` on `P4 - P0`: used by `(P4-P0, W1)`, `(P4-P0, W2)`, and `(P4-P0, W4)`. -/
private lemma mover_Y_div_L0_P4P0 :
    let LY : Stage2.V 1 ℤ := linFormV1 0 1 0
    ∃ (hLY_Q : mapV 1 (algebraMap ℤ ℚ) LY ≠ 0)
      (_ : 0 ≤ divHom 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q -
        Finsupp.single (ptPlace (goldBasePt ℚ 0)) 1),
      let f1 := toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q /
                toFuncFieldUnit 1 (goldLine (R := ℚ) 0) (goldLine_ne_zero 0)
      (ptPlace (goldBasePt (ZMod 2) 3) ∉ (redDiv_ZMod 2
        (divHom 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q - Finsupp.single (ptPlace (goldBasePt ℚ 0)) 1)).support) ∧
      (ptPlace (goldBasePt (ZMod 2) 0) ∉ (redDiv_ZMod 2
        (divHom 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q - Finsupp.single (ptPlace (goldBasePt ℚ 0)) 1)).support) ∧
      (∀ v ∈ (basisDiv0Q 2).1.support, ordAt v f1 = 0) ∧
      evalDiv f1 (basisDiv0Q 2).1 = 1 / 4 := by
  let LY : Stage2.V 1 ℤ := linFormV1 0 1 0
  have hLY_Q : mapV 1 (algebraMap ℤ ℚ) LY ≠ 0 := by
    rw [mapV_linFormV1]; exact linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by norm_num : (0 : ℚ) * 0 + 1 * 1 + 0 * 0 ≠ 0)
  have hLY_2 : mapV 1 (Int.castRingHom (ZMod 2)) LY ≠ 0 := by
    rw [mapV_linFormV1]; exact linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by simp : (0 : ZMod 2) * 0 + 1 * 1 + 0 * 0 ≠ 0)
  have hRY_nn : 0 ≤ divHom 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q -
      Finsupp.single (ptPlace (goldBasePt ℚ 0)) 1 :=
    RLine_lin_nonneg 0 1 0 0 hLY_Q (by norm_num)
  let f1 := toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q /
            toFuncFieldUnit 1 (goldLine (R := ℚ) 0) (goldLine_ne_zero 0)
  have ho4 : ordAt (ptPlace (P4_pt ℚ)) f1 = 0 := by
    rw [ordAt_div]
    have hnz : ∀ (V : Stage2.V 1 ℚ) (hV : V ≠ 0), evalV 1 V 1 1 1 ≠ 0 →
        ordAt (ptPlace (P4_pt ℚ)) (toFuncFieldUnit 1 V hV) = 0 := fun V hV hv => by
      have h0 : divHom 1 V hV (ptPlace (P4_pt ℚ)) = 0 := by
        by_contra hne
        have hpos : (0 : ℤ) < divHom 1 V hV (ptPlace (P4_pt ℚ)) :=
          lt_of_le_of_ne (divHom_nonneg 1 V hV _) (Ne.symm hne)
        rw [P4_pt, divHom_ptPlace_pos_iff] at hpos; exact hv hpos
      have hH : H_Z ℚ (ptPlace (P4_pt ℚ)) = 0 := by
        change H_Z ℚ (ptPlace (mkAffPt (1 : ℚ) 1 (by unfold qfPoly; ring))) = 0
        rw [ptPlace_mkAffPt]; exact H_Z_apply_fin _
      simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, hH, smul_zero, add_zero] at h0; exact h0
    rw [hnz _ hLY_Q (by rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num),
        hnz _ (goldLine_ne_zero 0) (by rw [goldLine_eq 0, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num), sub_self]
  have ho0 : ordAt (ptPlace (P0_pt ℚ)) f1 = 0 := by
    rw [ptPlace_P0, ordAt_div]
    change (infEmb ℚ .P0 (toFuncField 1 (mapV 1 (algebraMap ℤ ℚ) LY))).order -
      (infEmb ℚ .P0 (toFuncField 1 (goldLine 0))).order = 0
    rw [mapV_linFormV1, goldLine_eq 0, map_zero, map_one, (infEmb_lin_P0_order (F := ℚ) 1 0 one_ne_zero).1,
      (infEmb_lin_P0_order (F := ℚ) 1 3 one_ne_zero).1, sub_self]
  have hv4 : normRes (ptPlace (P4_pt ℚ)) f1.val = 1 / 4 := by
    change normRes (ptPlace (P4_pt ℚ))
      (toFuncField 1 (mapV 1 (algebraMap ℤ ℚ) LY) / toFuncField 1 (goldLine 0)) = 1 / 4
    rw [P4_pt, normRes_ptPlace_divHomRatio _ _ _ _ (by rw [goldLine_eq 0, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num),
      mapV_linFormV1, goldLine_eq 0, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring),
      evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num
  have hv0 : normRes (ptPlace (P0_pt ℚ)) f1.val = 1 := by
    rw [ptPlace_P0]
    simpa [f1] using normRes_inf_div_of_ord_eq (p := .P0)
      (u1 := toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q)
      (u2 := toFuncFieldUnit 1 (goldLine 0) (goldLine_ne_zero 0)) (g := -1) (c1 := 1) (c2 := 1) one_ne_zero
      (by simpa [toFuncFieldUnit, LY, mapV_linFormV1, map_zero, map_one] using infEmb_lin_P0_order (F := ℚ) 1 0 one_ne_zero)
      (by simpa [toFuncFieldUnit, goldLine_eq 0] using infEmb_lin_P0_order (F := ℚ) 1 3 one_ne_zero)
  refine ⟨hLY_Q, hRY_nn, ?_, ?_, ?_, ?_⟩
  · exact not_mem_redDiv_RLine_of_eval_ne 2 hLY_2 hLY_Q 0 3 (by decide)
      (by dsimp only
          have h0 : mapV 1 (Int.castRingHom (ZMod 2)) LY = linFormV1 0 1 0 := by rw [mapV_linFormV1]; simp
          rw [h0, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; decide)
  · exact not_mem_redDiv_RLine_base 2 hLY_2 hLY_Q 0 (by
      have hm2 : mapV 1 (Int.castRingHom (ZMod 2)) LY = linFormV1 0 1 0 := by rw [mapV_linFormV1]; simp
      rw [divHom_congr_eq 1 hm2 _ (hm2 ▸ hLY_2)]; exact divHom_lin_at_P0_eq_one 1 0 one_ne_zero _)
  · intro v hv
    rcases Finset.mem_union.mp (Finsupp.support_sub hv) with h1 | h0
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]; exact ho4
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h0)]; exact ho0
  · rw [evalDiv_basisDiv0Q_of_normRes 2 f1 (1 / 4) 1 ho4 ho0 hv4 hv0, div_one]

private lemma interGood_basis_WBasis_q2_20 :
    interGood 2 (basisDiv0Q 2) (WBasisQ 0) = inter2_W 2 0 := by
  have hmove_val : ∀ (f : (QfFuncField ℚ)ˣ) (Epos Eneg : Stage2.Div ℚ),
      0 ≤ Epos → 0 ≤ Eneg → (WBasisQ 0).1 + divFuncRaw f = Epos - Eneg →
      ptPlace (goldBasePt (ZMod 2) 3) ∉ (redDiv_ZMod 2 Epos).support →
      ptPlace (goldBasePt (ZMod 2) 0) ∉ (redDiv_ZMod 2 Epos).support →
      ptPlace (goldBasePt (ZMod 2) 3) ∉ (redDiv_ZMod 2 Eneg).support →
      ptPlace (goldBasePt (ZMod 2) 0) ∉ (redDiv_ZMod 2 Eneg).support →
      interGood 2 (basisDiv0Q 2) (WBasisQ 0) = -padicValRat 2 (evalDiv f (basisDiv0Q 2).1) := by
    intro f Epos Eneg hEp hEn hEq h1p h0p h1n h0n
    rw [interGood_symm]
    exact interGood_eq_neg_padicValRat 2 (disjoint_basisDiv0Q_WBasisQ 2 0).symm f
      (hEq ▸ disj_redAbs_of_R_avoid 2 2 Epos Eneg hEp hEn h1p h0p h1n h0n)
  obtain ⟨hLY_Q, hRY_nn, hnot_RY4, hnot_RY0, ho_f1, hev_f1⟩ := mover_Y_div_L0_P4P0
  let LY : Stage2.V 1 ℤ := linFormV1 0 1 0
  let L1 : Stage2.V 1 ℤ := linFormV1 1 1 1
  let Q2 : Stage2.V 2 ℤ := monToV 2 2 0 0 + monToV 2 1 0 1 + monToV 2 0 1 1
  have hQ2_ev : ∀ {R : Type} [CommRing R] (x y z : R), qfPoly x y z = 0 →
      evalV 2 (mapV 2 (Int.castRingHom R) Q2) x y z = x ^ 2 + x * z + y * z := fun {R} _ x y z hQ => by
    have hm : mapV 2 (Int.castRingHom R) Q2 =
        monToV 2 2 0 0 + monToV 2 1 0 1 + monToV 2 0 1 1 := by simp [Q2, mapV_add, mapV_monToV]
    rw [hm, evalV_add, evalV_add, evalV_monToV (by decide) x y z hQ,
      evalV_monToV (by decide) x y z hQ, evalV_monToV (by decide) x y z hQ]; ring
  have hL1_Q : mapV 1 (algebraMap ℤ ℚ) L1 ≠ 0 := by
    rw [mapV_linFormV1]; exact linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by norm_num : (1 : ℚ) * 1 + 1 * 0 + 1 * 0 ≠ 0)
  have hL1_2 : mapV 1 (Int.castRingHom (ZMod 2)) L1 ≠ 0 := by
    rw [mapV_linFormV1]; exact linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by simp : (1 : ZMod 2) * 1 + 1 * 0 + 1 * 0 ≠ 0)
  have hQ2_Q : mapV 2 (algebraMap ℤ ℚ) Q2 ≠ 0 := fun h0 => by
    have h := hQ2_ev (R := ℚ) 1 0 0 (by unfold qfPoly; ring)
    change evalV 2 (mapV 2 (algebraMap ℤ ℚ) Q2) 1 0 0 = _ at h; rw [h0, evalV_zero] at h; norm_num at h
  have hQ2_2 : mapV 2 (Int.castRingHom (ZMod 2)) Q2 ≠ 0 := fun h0 => by
    have h := hQ2_ev (R := ZMod 2) 1 0 0 (by unfold qfPoly; ring); rw [h0, evalV_zero] at h; simp at h
  have hRQ2_nn : 0 ≤ divHom 2 (mapV 2 (algebraMap ℤ ℚ) Q2) hQ2_Q -
      Finsupp.single (ptPlace (goldBasePt ℚ 1)) 1 := fun v => by
    dsimp only [Finsupp.sub_apply, Finsupp.zero_apply]
    by_cases hv : v = ptPlace (goldBasePt ℚ 1)
    · subst hv; rw [Finsupp.single_eq_same]
      have hpos : (0 : ℤ) < divHom 2 (mapV 2 (algebraMap ℤ ℚ) Q2) hQ2_Q (ptPlace (P1_pt ℚ)) := by
        rw [P1_pt, divHom_ptPlace_pos_iff]
        have h := hQ2_ev (R := ℚ) 0 1 0 (by unfold qfPoly; ring)
        change evalV 2 (mapV 2 (algebraMap ℤ ℚ) Q2) 0 1 0 = _ at h; rw [h]; ring
      dsimp only [goldBasePt]; omega
    · rw [Finsupp.single_eq_of_ne hv, sub_zero]; exact divHom_nonneg 2 _ _ v
  let f1 := toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q /
            toFuncFieldUnit 1 (goldLine (R := ℚ) 0) (goldLine_ne_zero 0)
  let f2 := (toFuncFieldUnit 1 (goldLine (R := ℚ) 1) (goldLine_ne_zero 1) *
             toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) L1) hL1_Q) /
            toFuncFieldUnit 2 (mapV 2 (algebraMap ℤ ℚ) Q2) hQ2_Q
  have hmv : (WBasisQ 0).1 + divFuncRaw (f1 * f2) =
      ((divHom 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q - Finsupp.single (ptPlace (goldBasePt ℚ 0)) 1) +
       divHom 1 (mapV 1 (algebraMap ℤ ℚ) L1) hL1_Q) -
      (divHom 2 (mapV 2 (algebraMap ℤ ℚ) Q2) hQ2_Q - Finsupp.single (ptPlace (goldBasePt ℚ 1)) 1) := by
    have hdf : divFuncRaw (f1 * f2) =
        (divHom 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q - divHom 1 (goldLine 0) (goldLine_ne_zero 0)) +
        (divHom 1 (goldLine 1) (goldLine_ne_zero 1) + divHom 1 (mapV 1 (algebraMap ℤ ℚ) L1) hL1_Q -
         divHom 2 (mapV 2 (algebraMap ℤ ℚ) Q2) hQ2_Q) := by
      ext v; simp only [f1, f2, divHom, divFuncRaw_apply, ordAt_mul, ordAt_div,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul]; ring
    change RLineF ℚ 0 - RLineF ℚ 1 + divFuncRaw (f1 * f2) = _; simp only [RLineF, hdf]; abel
  have hnot_L1 : ∀ j : Fin 4, j = 3 ∨ j = 0 →
      ptPlace (goldBasePt (ZMod 2) j) ∉ (redDiv_ZMod 2 (divHom 1 (mapV 1 (algebraMap ℤ ℚ) L1) hL1_Q)).support := by
    intro j hj hmem
    rw [redDiv_ZMod, specDiv_divHom_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 2)) L1 hL1_2, Finsupp.mem_support_iff] at hmem
    have hpos : (0 : ℤ) < divHom 1 (mapV 1 (Int.castRingHom (ZMod 2)) L1) hL1_2 (ptPlace (goldBasePt (ZMod 2) j)) :=
      lt_of_le_of_ne (divHom_nonneg 1 _ _ _) (Ne.symm hmem)
    rcases hj with rfl | rfl <;>
      (dsimp only [goldBasePt, P4_pt, P0_pt] at hpos;
       rw [divHom_ptPlace_pos_iff, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)] at hpos;
       ring_nf at hpos; exact one_ne_zero hpos)
  have hnot_Q2 : ∀ j : Fin 4, j = 3 ∨ j = 0 →
      ptPlace (goldBasePt (ZMod 2) j) ∉ (redDiv_ZMod 2
        (divHom 2 (mapV 2 (algebraMap ℤ ℚ) Q2) hQ2_Q - Finsupp.single (ptPlace (goldBasePt ℚ 1)) 1)).support := by
    intro j hj hmem
    rw [map_sub, redDiv_ZMod, specDiv_divHom_primitive (R := ℤ) (K := ℚ) (Int.castRingHom (ZMod 2)) Q2 hQ2_2,
      specDiv_ptPlace, show specPt ℤ (Int.castRingHom (ZMod 2)) (goldBasePt ℚ 1) = goldBasePt (ZMod 2) 1 from goldBasePt_red_ZMod 2 1,
      Finsupp.mem_support_iff, Finsupp.sub_apply] at hmem
    have hne1 : ptPlace (goldBasePt (ZMod 2) j) ≠ ptPlace (goldBasePt (ZMod 2) 1) := fun h => by
      rcases hj with rfl | rfl <;> exact goldBasePt_ne_ZMod 2 (by decide) (ptPlace_injective (ZMod 2) h)
    rw [Finsupp.single_eq_of_ne hne1, sub_zero] at hmem
    have hpos : (0 : ℤ) < divHom 2 (mapV 2 (Int.castRingHom (ZMod 2)) Q2) hQ2_2 (ptPlace (goldBasePt (ZMod 2) j)) :=
      lt_of_le_of_ne (divHom_nonneg 2 _ _ _) (Ne.symm hmem)
    rcases hj with rfl | rfl <;>
      (dsimp only [goldBasePt, P4_pt, P0_pt] at hpos;
       rw [divHom_ptPlace_pos_iff, hQ2_ev (R := ZMod 2) _ _ _ (by unfold qfPoly; ring)] at hpos;
       ring_nf at hpos; exact one_ne_zero hpos)
  have hnot_sum : ∀ j : Fin 4, j = 3 ∨ j = 0 →
      ptPlace (goldBasePt (ZMod 2) j) ∉ (redDiv_ZMod 2
        ((divHom 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q - Finsupp.single (ptPlace (goldBasePt ℚ 0)) 1) +
         divHom 1 (mapV 1 (algebraMap ℤ ℚ) L1) hL1_Q)).support := fun j hj hmem => by
    rw [map_add] at hmem
    rcases Finset.mem_union.mp (Finsupp.support_add hmem) with h1 | h2
    · rcases hj with rfl | rfl; exact hnot_RY4 h1; exact hnot_RY0 h1
    · exact hnot_L1 j hj h2
  rw [hmove_val (f1 * f2) _ _ (add_nonneg hRY_nn (divHom_nonneg 1 _ _)) hRQ2_nn hmv
    (hnot_sum 3 (Or.inl rfl)) (hnot_sum 0 (Or.inr rfl)) (hnot_Q2 3 (Or.inl rfl)) (hnot_Q2 0 (Or.inr rfl))]
  have hmul_ne : mulV 1 1 (goldLine (R := ℚ) 1) (mapV 1 (algebraMap ℤ ℚ) L1) ≠ 0 :=
    fun h0 => mul_ne_zero (toFuncFieldUnit 1 (goldLine 1) (goldLine_ne_zero 1)).ne_zero
      (toFuncFieldUnit 1 _ hL1_Q).ne_zero (by
        have h := toFuncField_mulV 1 1 (goldLine (R := ℚ) 1) (mapV 1 (algebraMap ℤ ℚ) L1)
        rw [h0, map_zero] at h; exact h.symm)
  have hf2_eq : f2 = toFuncFieldUnit 2 (mulV 1 1 (goldLine 1) (mapV 1 (algebraMap ℤ ℚ) L1)) hmul_ne /
      toFuncFieldUnit 2 (mapV 2 (algebraMap ℤ ℚ) Q2) hQ2_Q := by
    apply Units.ext
    change toFuncField 1 (goldLine 1) * toFuncField 1 (mapV 1 (algebraMap ℤ ℚ) L1) /
        toFuncField 2 (mapV 2 (algebraMap ℤ ℚ) Q2) =
      toFuncField (1 + 1) (mulV 1 1 (goldLine 1) (mapV 1 (algebraMap ℤ ℚ) L1)) /
        toFuncField 2 (mapV 2 (algebraMap ℤ ℚ) Q2)
    rw [toFuncField_mulV 1 1]
  have hmul_ev : ∀ x y z : ℚ, qfPoly x y z = 0 →
      evalV 2 (mulV 1 1 (goldLine 1) (mapV 1 (algebraMap ℤ ℚ) L1)) x y z =
      (x - 3 * z) * (x + y + z) := fun x y z hQ => by
    have h := evalV_mulV 1 1 (goldLine (R := ℚ) 1) (mapV 1 (algebraMap ℤ ℚ) L1) x y z hQ
    change evalV 2 _ x y z = _ at h
    rw [h, goldLine_eq 1, mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ hQ,
      evalV_linFormV1 _ _ _ _ _ _ hQ]; simp only [map_one]; ring
  have hev_f2 : evalDiv f2 (basisDiv0Q 2).1 = -2 := by
    have h := evalDiv_divHomRatio_ptPlace (d := 2) (F := ℚ)
      (A := mulV 1 1 (goldLine 1) (mapV 1 (algebraMap ℤ ℚ) L1))
      (B := mapV 2 (algebraMap ℤ ℚ) Q2)
      (x1 := 1) (y1 := 1) (z1 := 1) (x2 := 1) (y2 := 0) (z2 := 0)
      (hne1 := Or.inl one_ne_zero) (hQ1 := by unfold qfPoly; ring)
      (hne2 := Or.inl one_ne_zero) (hQ2 := by unfold qfPoly; ring)
      (by rw [hmul_ev 1 1 1 (by unfold qfPoly; ring)]; norm_num)
      (by have := hQ2_ev (R := ℚ) 1 1 1 (by unfold qfPoly; ring); change evalV 2 (mapV 2 (algebraMap ℤ ℚ) Q2) 1 1 1 = _ at this; rw [this]; norm_num)
      (by rw [hmul_ev 1 0 0 (by unfold qfPoly; ring)]; norm_num)
      (by have := hQ2_ev (R := ℚ) 1 0 0 (by unfold qfPoly; ring); change evalV 2 (mapV 2 (algebraMap ℤ ℚ) Q2) 1 0 0 = _ at this; rw [this]; norm_num)
    change evalDiv f2 (Finsupp.single (ptPlace (P4_pt ℚ)) 1 -
      Finsupp.single (ptPlace (P0_pt ℚ)) 1) = -2
    rw [hf2_eq, show P4_pt ℚ = mkPt 1 1 1 (Or.inl one_ne_zero) (by unfold qfPoly; ring) from rfl,
      show P0_pt ℚ = mkPt 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring) from rfl, h,
      hmul_ev 1 1 1 (by unfold qfPoly; ring), hmul_ev 1 0 0 (by unfold qfPoly; ring)]
    have hq4 := hQ2_ev (R := ℚ) 1 1 1 (by unfold qfPoly; ring)
    have hq0 := hQ2_ev (R := ℚ) 1 0 0 (by unfold qfPoly; ring)
    change evalV 2 (mapV 2 (algebraMap ℤ ℚ) Q2) 1 1 1 = _ at hq4
    change evalV 2 (mapV 2 (algebraMap ℤ ℚ) Q2) 1 0 0 = _ at hq0
    rw [hq4, hq0]; norm_num
  have ho_f2 : ∀ v ∈ (basisDiv0Q 2).1.support, ordAt v f2 = 0 := fun v hv => by
    have hnz : ∀ (x y z : ℚ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0),
        evalV 2 (mulV 1 1 (goldLine 1) (mapV 1 (algebraMap ℤ ℚ) L1)) x y z ≠ 0 →
        evalV 2 (mapV 2 (algebraMap ℤ ℚ) Q2) x y z ≠ 0 →
        ordAt (ptPlace (mkPt x y z hne hQ)) f2 = 0 := fun x y z hne hQ hA hB => by
      rw [hf2_eq, ordAt_div]
      have h0 : ∀ (E : Stage2.V 2 ℚ) (hE : E ≠ 0), evalV 2 E x y z ≠ 0 →
          divHom 2 E hE (ptPlace (mkPt x y z hne hQ)) = 0 := fun E hE hv => by
        by_contra hne0
        have hpos : (0 : ℤ) < divHom 2 E hE (ptPlace (mkPt x y z hne hQ)) :=
          lt_of_le_of_ne (divHom_nonneg 2 E hE _) (Ne.symm hne0)
        rw [divHom_ptPlace_pos_iff] at hpos; exact hv hpos
      have h1 := h0 _ hmul_ne hA; have h2 := h0 _ hQ2_Q hB
      simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul] at h1 h2; omega
    rcases Finset.mem_union.mp (Finsupp.support_sub hv) with h1 | h0
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
      exact hnz 1 1 1 (Or.inl one_ne_zero) (by unfold qfPoly; ring) (by rw [hmul_ev 1 1 1 (by unfold qfPoly; ring)]; norm_num)
        (by have := hQ2_ev (R := ℚ) 1 1 1 (by unfold qfPoly; ring); change evalV 2 (mapV 2 (algebraMap ℤ ℚ) Q2) 1 1 1 = _ at this; rw [this]; norm_num)
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h0)]
      exact hnz 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring) (by rw [hmul_ev 1 0 0 (by unfold qfPoly; ring)]; norm_num)
        (by have := hQ2_ev (R := ℚ) 1 0 0 (by unfold qfPoly; ring); change evalV 2 (mapV 2 (algebraMap ℤ ℚ) Q2) 1 0 0 = _ at this; rw [this]; norm_num)
  rw [evalDiv_mul f1 f2 ho_f1 ho_f2, hev_f1, hev_f2,
    show (1 / 4 : ℚ) * (-2) = -((2 : ℚ)⁻¹) by norm_num, padicValRat.neg, padicValRat.inv]
  have : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide : 1 < 2)
  simp [inter2_W, this]

private lemma interGood_basis_WBasis_q2 (i k : Fin 3) :
    interGood 2 (basisDiv0Q i) (WBasisQ k) = inter2_W i k := by
  have hzero_of_disj : Disjoint (redAbs 2 (WBasisQ k).1).support (redAbs 2 (basisDiv0Q i).1).support →
      interGood 2 (basisDiv0Q i) (WBasisQ k) = 0 := fun hd => interGood_eq_zero_of_disj_redAbs 2 hd.symm
  have hmove_val : ∀ (f : (QfFuncField ℚ)ˣ) (Epos Eneg : Stage2.Div ℚ),
      0 ≤ Epos → 0 ≤ Eneg → (WBasisQ k).1 + divFuncRaw f = Epos - Eneg →
      ptPlace (goldBasePt (ZMod 2) i.succ) ∉ (redDiv_ZMod 2 Epos).support →
      ptPlace (goldBasePt (ZMod 2) 0) ∉ (redDiv_ZMod 2 Epos).support →
      ptPlace (goldBasePt (ZMod 2) i.succ) ∉ (redDiv_ZMod 2 Eneg).support →
      ptPlace (goldBasePt (ZMod 2) 0) ∉ (redDiv_ZMod 2 Eneg).support →
      interGood 2 (basisDiv0Q i) (WBasisQ k) = -padicValRat 2 (evalDiv f (basisDiv0Q i).1) := by
    intro f Epos Eneg hEp hEn hEq h1p h0p h1n h0n
    rw [interGood_symm]
    exact interGood_eq_neg_padicValRat 2 (disjoint_basisDiv0Q_WBasisQ i k).symm f
      (hEq ▸ disj_redAbs_of_R_avoid 2 i Epos Eneg hEp hEn h1p h0p h1n h0n)
  match i, k with
  | 0, 0 => exact hzero_of_disj (disj_redAbs_of_R_avoid 2 0 (RLineF ℚ 0) (RLineF ℚ 1) (RLineF_nonneg 0) (RLineF_nonneg 1)
      (RLineQ_not_mem_red 2 0 1 trivial) (RLineQ_not_mem_red 2 0 0 trivial) (RLineQ_not_mem_red 2 1 1 zmod2_3_ne) (RLineQ_not_mem_red 2 1 0 trivial))
  | 0, 1 => exact hzero_of_disj (disj_redAbs_of_R_avoid 2 0 (RLineF ℚ 0) (RLineF ℚ 2) (RLineF_nonneg 0) (RLineF_nonneg 2)
      (RLineQ_not_mem_red 2 0 1 trivial) (RLineQ_not_mem_red 2 0 0 trivial) (RLineQ_not_mem_red 2 2 1 trivial) (RLineQ_not_mem_red 2 2 0 trivial))
  | 0, 2 => exact hzero_of_disj (disj_redAbs_of_R_avoid 2 0 (RLineF ℚ 0) (RLineF ℚ 3) (RLineF_nonneg 0) (RLineF_nonneg 3)
      (RLineQ_not_mem_red 2 0 1 trivial) (RLineQ_not_mem_red 2 0 0 trivial) (RLineQ_not_mem_red 2 3 1 trivial) (RLineQ_not_mem_red 2 3 0 trivial))
  | 1, 0 => exact hzero_of_disj (disj_redAbs_of_R_avoid 2 1 (RLineF ℚ 0) (RLineF ℚ 1) (RLineF_nonneg 0) (RLineF_nonneg 1)
      (RLineQ_not_mem_red 2 0 2 trivial) (RLineQ_not_mem_red 2 0 0 trivial) (RLineQ_not_mem_red 2 1 2 trivial) (RLineQ_not_mem_red 2 1 0 trivial))
  | 1, 1 =>
    let LxmY : Stage2.V 1 ℤ := linFormV1 1 (-1) 0
    have hQ_ne : mapV 1 (algebraMap ℤ ℚ) LxmY ≠ 0 := by
      rw [mapV_linFormV1]; exact linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by norm_num : (1 : ℚ) * 1 + (-1) * 0 + 0 * 0 ≠ 0)
    have h2_ne : mapV 1 (Int.castRingHom (ZMod 2)) LxmY ≠ 0 := by
      rw [mapV_linFormV1]; exact linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by simp : (1 : ZMod 2) * 1 + (-1) * 0 + 0 * 0 ≠ 0)
    have hR_nn := RLine_lin_nonneg 1 (-1) 0 2 hQ_ne (by norm_num)
    let f := toFuncFieldUnit 1 (goldLine (R := ℚ) 2) (goldLine_ne_zero 2) /
             toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) LxmY) hQ_ne
    have hmv : (WBasisQ 1).1 + divFuncRaw f =
        RLineF ℚ 0 - (divHom 1 (mapV 1 (algebraMap ℤ ℚ) LxmY) hQ_ne -
          Finsupp.single (ptPlace (goldBasePt ℚ 2)) 1) := by
      have hdf : divFuncRaw f = divHom 1 (goldLine 2) (goldLine_ne_zero 2) -
          divHom 1 (mapV 1 (algebraMap ℤ ℚ) LxmY) hQ_ne := by
        ext v; simp only [f, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
      change RLineF ℚ 0 - RLineF ℚ 2 + divFuncRaw f = _; simp only [RLineF, hdf]; abel
    rw [hmove_val f _ _ (RLineF_nonneg 0) hR_nn hmv
      (RLineQ_not_mem_red 2 0 2 trivial) (RLineQ_not_mem_red 2 0 0 trivial)
      (not_mem_redDiv_RLine_base 2 h2_ne hQ_ne 2 (by
        have hm2 : mapV 1 (Int.castRingHom (ZMod 2)) LxmY = linFormV1 1 (-1) 0 := by rw [mapV_linFormV1]; simp
        rw [divHom_congr_eq 1 hm2 _ (hm2 ▸ h2_ne)]; exact divHom_lin_at_P2_eq_one 1 0 (by simp) _))
      (not_mem_redDiv_RLine_of_eval_ne 2 h2_ne hQ_ne 2 0 (by decide)
        (by rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; simp))]
    have hmQ : mapV 1 (algebraMap ℤ ℚ) LxmY = linFormV1 1 (-1) 0 := by rw [mapV_linFormV1]; simp
    have ho2 : ordAt (ptPlace (P2_pt ℚ)) f = 0 := by
      rw [ptPlace_P2, ordAt_div]
      change (infEmb ℚ .P2 (toFuncField 1 (goldLine 2))).order -
        (infEmb ℚ .P2 (toFuncField 1 (mapV 1 (algebraMap ℤ ℚ) LxmY))).order = 0
      rw [goldLine_eq 2, hmQ, (infEmb_lin_P2_order (F := ℚ) 1 1 (by norm_num)).1,
        (infEmb_lin_P2_order (F := ℚ) 1 0 (by norm_num)).1, sub_self]
    have ho0 : ordAt (ptPlace (P0_pt ℚ)) f = 0 := by
      rw [ptPlace_P0, ordAt_div]
      change (infEmb ℚ .P0 (toFuncField 1 (goldLine 2))).order -
        (infEmb ℚ .P0 (toFuncField 1 (mapV 1 (algebraMap ℤ ℚ) LxmY))).order = 0
      rw [goldLine_eq 2, hmQ, ordAt_P0_lin_x, ordAt_P0_lin_x, sub_self]
    have hv2 : normRes (ptPlace (P2_pt ℚ)) f.val = 2 := by
      rw [ptPlace_P2]
      simpa [f] using normRes_inf_div_of_ord_eq (p := .P2)
        (u1 := toFuncFieldUnit 1 (goldLine 2) (goldLine_ne_zero 2))
        (u2 := toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) LxmY) hQ_ne) (g := 0) (c1 := 2) (c2 := 1) one_ne_zero
        (by simp only [toFuncFieldUnit, Units.val_mk0, goldLine_eq 2]
            simpa [show (1 : ℚ) + 1 = 2 by norm_num] using infEmb_lin_P2_order (F := ℚ) 1 1 (by norm_num))
        (by simp only [toFuncFieldUnit, Units.val_mk0, hmQ]
            simpa using infEmb_lin_P2_order (F := ℚ) 1 0 (by norm_num))
    have hv0 : normRes (ptPlace (P0_pt ℚ)) f.val = 1 := by
      change normRes (ptPlace (P0_pt ℚ))
        (toFuncField 1 (goldLine 2) / toFuncField 1 (mapV 1 (algebraMap ℤ ℚ) LxmY)) = 1
      rw [P0_pt, normRes_ptPlace_divHomRatio _ _ _ _ (by rw [hmQ, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num),
        goldLine_eq 2, hmQ, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring),
        evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num
    rw [evalDiv_basisDiv0Q_of_normRes 1 f 2 1 ho2 ho0 hv2 hv0, div_one]
    have : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide : 1 < 2)
    simp [inter2_W, this]
  | 1, 2 =>
    let LxmZ : Stage2.V 1 ℤ := linFormV1 1 0 (-1)
    have hQ_ne : mapV 1 (algebraMap ℤ ℚ) LxmZ ≠ 0 := by
      rw [mapV_linFormV1]; exact linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by norm_num : (1 : ℚ) * 1 + 0 * 0 + (-1) * 0 ≠ 0)
    have h2_ne : mapV 1 (Int.castRingHom (ZMod 2)) LxmZ ≠ 0 := by
      rw [mapV_linFormV1]; exact linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by simp : (1 : ZMod 2) * 1 + 0 * 0 + (-1) * 0 ≠ 0)
    have hmQ : mapV 1 (algebraMap ℤ ℚ) LxmZ = linFormV1 1 0 (-1) := by rw [mapV_linFormV1]; simp
    have hR_nn := RLine_lin_nonneg 1 0 (-1) 3 hQ_ne (by norm_num)
    let f := toFuncFieldUnit 1 (goldLine (R := ℚ) 3) (goldLine_ne_zero 3) /
             toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) LxmZ) hQ_ne
    have hmv : (WBasisQ 2).1 + divFuncRaw f =
        RLineF ℚ 0 - (divHom 1 (mapV 1 (algebraMap ℤ ℚ) LxmZ) hQ_ne -
          Finsupp.single (ptPlace (goldBasePt ℚ 3)) 1) := by
      have hdf : divFuncRaw f = divHom 1 (goldLine 3) (goldLine_ne_zero 3) -
          divHom 1 (mapV 1 (algebraMap ℤ ℚ) LxmZ) hQ_ne := by
        ext v; simp only [f, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
      change RLineF ℚ 0 - RLineF ℚ 3 + divFuncRaw f = _; simp only [RLineF, hdf]; abel
    rw [hmove_val f _ _ (RLineF_nonneg 0) hR_nn hmv
      (RLineQ_not_mem_red 2 0 2 trivial) (RLineQ_not_mem_red 2 0 0 trivial)
      (not_mem_redDiv_RLine_of_eval_ne 2 h2_ne hQ_ne 3 2 (by decide)
        (by dsimp only
            have h0 : mapV 1 (Int.castRingHom (ZMod 2)) LxmZ = linFormV1 1 0 (-1) := by rw [mapV_linFormV1]; simp
            rw [h0, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; decide))
      (not_mem_redDiv_RLine_of_eval_ne 2 h2_ne hQ_ne 3 0 (by decide)
        (by dsimp only
            have h0 : mapV 1 (Int.castRingHom (ZMod 2)) LxmZ = linFormV1 1 0 (-1) := by rw [mapV_linFormV1]; simp
            rw [h0, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; decide))]
    have hev := evalDiv_divHomRatio_ptPlace (d := 1) (F := ℚ)
      (A := goldLine (R := ℚ) 3) (B := mapV 1 (algebraMap ℤ ℚ) LxmZ)
      (x1 := 1) (y1 := 1) (z1 := 0) (x2 := 1) (y2 := 0) (z2 := 0)
      (hne1 := Or.inl one_ne_zero) (hQ1 := by unfold qfPoly; ring)
      (hne2 := Or.inl one_ne_zero) (hQ2 := by unfold qfPoly; ring)
      (by rw [goldLine_eq 3, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num)
      (by rw [hmQ, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num)
      (by rw [goldLine_eq 3, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num)
      (by rw [hmQ, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num)
    dsimp only at hev
    change -padicValRat 2 (evalDiv f (Finsupp.single (ptPlace (P2_pt ℚ)) 1 -
      Finsupp.single (ptPlace (P0_pt ℚ)) 1)) = _
    rw [show P2_pt ℚ = mkPt 1 1 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring) from rfl,
      show P0_pt ℚ = mkPt 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring) from rfl, show f = _ from rfl, hev,
      goldLine_eq 3, hmQ, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring),
      evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring),
      evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring),
      evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]
    norm_num [inter2_W]
    have : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide : 1 < 2)
    exact this
  | 2, k' =>
    by_cases hk0 : k' = 0
    · subst hk0; exact interGood_basis_WBasis_q2_20
    have hk12 : k' = 1 ∨ k' = 2 := by fin_cases k' <;> simp_all
    obtain ⟨hLY_Q, hRY_nn, hnot_RY4, hnot_RY0, _, hev_f1⟩ := mover_Y_div_L0_P4P0
    let LY : Stage2.V 1 ℤ := linFormV1 0 1 0
    let f := toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q /
             toFuncFieldUnit 1 (goldLine (R := ℚ) 0) (goldLine_ne_zero 0)
    have hmv : (WBasisQ k').1 + divFuncRaw f =
        (divHom 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q - Finsupp.single (ptPlace (goldBasePt ℚ 0)) 1) -
        RLineF ℚ k'.succ := by
      have hdf : divFuncRaw f = divHom 1 (mapV 1 (algebraMap ℤ ℚ) LY) hLY_Q -
          divHom 1 (goldLine 0) (goldLine_ne_zero 0) := by
        ext v; simp only [f, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
      change RLineF ℚ 0 - RLineF ℚ k'.succ + divFuncRaw f = _; simp only [RLineF, hdf]; abel
    have hnot_k3 : ptPlace (goldBasePt (ZMod 2) 3) ∉ (redDiv_ZMod 2 (RLineF ℚ k'.succ)).support := by
      rcases hk12 with rfl | rfl
      · exact RLineQ_not_mem_red 2 2 3 trivial
      · exact RLineQ_not_mem_red 2 3 3 zmod2_3_ne
    have hnot_k0 : ptPlace (goldBasePt (ZMod 2) 0) ∉ (redDiv_ZMod 2 (RLineF ℚ k'.succ)).support := by
      rcases hk12 with rfl | rfl
      · exact RLineQ_not_mem_red 2 2 0 trivial
      · exact RLineQ_not_mem_red 2 3 0 trivial
    rw [hmove_val f _ _ hRY_nn (RLineF_nonneg k'.succ) hmv hnot_RY4 hnot_RY0 hnot_k3 hnot_k0,
      hev_f1, show (1 / 4 : ℚ) = ((2 : ℚ) * 2)⁻¹ by norm_num, padicValRat.inv,
      padicValRat.mul (by norm_num) (by norm_num)]
    have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide : 1 < 2)
    rcases hk12 with rfl | rfl <;> simp [inter2_W, h2]

private lemma interGood_basis_WBasis_q3 (i k : Fin 3) :
    interGood 3 (basisDiv0Q i) (WBasisQ k) = inter3_W i k := by
  have hzero_of_disj : Disjoint (redAbs 3 (WBasisQ k).1).support (redAbs 3 (basisDiv0Q i).1).support →
      interGood 3 (basisDiv0Q i) (WBasisQ k) = 0 := fun hd => interGood_eq_zero_of_disj_redAbs 3 hd.symm
  have hmove_val : ∀ (f : (QfFuncField ℚ)ˣ) (Epos Eneg : Stage2.Div ℚ),
      0 ≤ Epos → 0 ≤ Eneg → (WBasisQ k).1 + divFuncRaw f = Epos - Eneg →
      ptPlace (goldBasePt (ZMod 3) i.succ) ∉ (redDiv_ZMod 3 Epos).support →
      ptPlace (goldBasePt (ZMod 3) 0) ∉ (redDiv_ZMod 3 Epos).support →
      ptPlace (goldBasePt (ZMod 3) i.succ) ∉ (redDiv_ZMod 3 Eneg).support →
      ptPlace (goldBasePt (ZMod 3) 0) ∉ (redDiv_ZMod 3 Eneg).support →
      interGood 3 (basisDiv0Q i) (WBasisQ k) = -padicValRat 3 (evalDiv f (basisDiv0Q i).1) := by
    intro f Epos Eneg hEp hEn hEq h1p h0p h1n h0n
    rw [interGood_symm]
    exact interGood_eq_neg_padicValRat 3 (disjoint_basisDiv0Q_WBasisQ i k).symm f
      (hEq ▸ disj_redAbs_of_R_avoid 3 i Epos Eneg hEp hEn h1p h0p h1n h0n)
  match i, k with
  | 0, 0 =>
    let LxpZ : Stage2.V 1 ℤ := linFormV1 1 0 1
    have hmQ : mapV 1 (algebraMap ℤ ℚ) LxpZ = linFormV1 1 0 1 := by rw [mapV_linFormV1]; simp
    have hQ_ne : mapV 1 (algebraMap ℤ ℚ) LxpZ ≠ 0 := by
      rw [hmQ]; exact linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by norm_num : (1 : ℚ) * 1 + 0 * 0 + 1 * 0 ≠ 0)
    have h3_ne : mapV 1 (Int.castRingHom (ZMod 3)) LxpZ ≠ 0 := by
      rw [mapV_linFormV1]; exact linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by simp : (1 : ZMod 3) * 1 + 0 * 0 + 1 * 0 ≠ 0)
    have hR_nn := RLine_lin_nonneg 1 0 1 1 hQ_ne (by norm_num)
    let f := toFuncFieldUnit 1 (goldLine (R := ℚ) 1) (goldLine_ne_zero 1) /
             toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) LxpZ) hQ_ne
    have hmv : (WBasisQ 0).1 + divFuncRaw f =
        RLineF ℚ 0 - (divHom 1 (mapV 1 (algebraMap ℤ ℚ) LxpZ) hQ_ne -
          Finsupp.single (ptPlace (goldBasePt ℚ 1)) 1) := by
      have hdf : divFuncRaw f = divHom 1 (goldLine 1) (goldLine_ne_zero 1) -
          divHom 1 (mapV 1 (algebraMap ℤ ℚ) LxpZ) hQ_ne := by
        ext v; simp only [f, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
      change RLineF ℚ 0 - RLineF ℚ 1 + divFuncRaw f = _; simp only [RLineF, hdf]; abel
    rw [hmove_val f _ _ (RLineF_nonneg 0) hR_nn hmv
      (RLineQ_not_mem_red 3 0 1 trivial) (RLineQ_not_mem_red 3 0 0 trivial)
      (not_mem_redDiv_RLine_base 3 h3_ne hQ_ne 1 (by
        have hm3 : mapV 1 (Int.castRingHom (ZMod 3)) LxpZ = linFormV1 1 0 1 := by rw [mapV_linFormV1]; simp
        rw [divHom_congr_eq 1 hm3 _ (hm3 ▸ h3_ne)]; exact divHom_lin_at_P1_eq_one 1 1 one_ne_zero _))
      (not_mem_redDiv_RLine_of_eval_ne 3 h3_ne hQ_ne 1 0 (by decide)
        (by rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; simp))]
    have ho1 : ordAt (ptPlace (P1_pt ℚ)) f = 0 := by
      rw [ptPlace_P1, ordAt_div]
      change (infEmb ℚ .P1 (toFuncField 1 (goldLine 1))).order -
        (infEmb ℚ .P1 (toFuncField 1 (mapV 1 (algebraMap ℤ ℚ) LxpZ))).order = 0
      rw [goldLine_eq 1, hmQ, (infEmb_lin_P1_order (F := ℚ) 1 (-3) (by norm_num)).1,
        (infEmb_lin_P1_order (F := ℚ) 1 1 one_ne_zero).1, sub_self]
    have ho0 : ordAt (ptPlace (P0_pt ℚ)) f = 0 := by
      rw [ptPlace_P0, ordAt_div]
      change (infEmb ℚ .P0 (toFuncField 1 (goldLine 1))).order -
        (infEmb ℚ .P0 (toFuncField 1 (mapV 1 (algebraMap ℤ ℚ) LxpZ))).order = 0
      rw [goldLine_eq 1, hmQ, ordAt_P0_lin_x, ordAt_P0_lin_x, sub_self]
    have hv1 : normRes (ptPlace (P1_pt ℚ)) f.val = -3 := by
      rw [ptPlace_P1]
      simpa [f] using normRes_inf_div_of_ord_eq (p := .P1)
        (u1 := toFuncFieldUnit 1 (goldLine 1) (goldLine_ne_zero 1))
        (u2 := toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) LxpZ) hQ_ne) (g := 0) (c1 := -3) (c2 := 1) one_ne_zero
        (by simp only [toFuncFieldUnit, Units.val_mk0, goldLine_eq 1]; exact infEmb_lin_P1_order (F := ℚ) 1 (-3) (by norm_num))
        (by simp only [toFuncFieldUnit, Units.val_mk0, hmQ]; exact infEmb_lin_P1_order (F := ℚ) 1 1 one_ne_zero)
    have hv0 : normRes (ptPlace (P0_pt ℚ)) f.val = 1 := by
      change normRes (ptPlace (P0_pt ℚ))
        (toFuncField 1 (goldLine 1) / toFuncField 1 (mapV 1 (algebraMap ℤ ℚ) LxpZ)) = 1
      rw [P0_pt, normRes_ptPlace_divHomRatio _ _ _ _ (by rw [hmQ, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num),
        goldLine_eq 1, hmQ, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring),
        evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num
    rw [evalDiv_basisDiv0Q_of_normRes 0 f (-3) 1 ho1 ho0 hv1 hv0, div_one, padicValRat.neg]
    have : padicValRat 3 (3 : ℚ) = 1 := by simpa using padicValRat.self (p := 3) (by decide : 1 < 3)
    simp [inter3_W, this]
  | 2, 2 =>
    let LxmY : Stage2.V 1 ℤ := linFormV1 1 (-1) 0
    have hmQ : mapV 1 (algebraMap ℤ ℚ) LxmY = linFormV1 1 (-1) 0 := by rw [mapV_linFormV1]; simp
    have hQ_ne : mapV 1 (algebraMap ℤ ℚ) LxmY ≠ 0 := by
      rw [hmQ]; exact linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by norm_num : (1 : ℚ) * 1 + (-1) * 0 + 0 * 0 ≠ 0)
    have h3_ne : mapV 1 (Int.castRingHom (ZMod 3)) LxmY ≠ 0 := by
      rw [mapV_linFormV1]; exact linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by simp : (1 : ZMod 3) * 1 + (-1) * 0 + 0 * 0 ≠ 0)
    have hR_nn := RLine_lin_nonneg 1 (-1) 0 3 hQ_ne (by norm_num)
    let f := toFuncFieldUnit 1 (goldLine (R := ℚ) 3) (goldLine_ne_zero 3) /
             toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) LxmY) hQ_ne
    have hmv : (WBasisQ 2).1 + divFuncRaw f =
        RLineF ℚ 0 - (divHom 1 (mapV 1 (algebraMap ℤ ℚ) LxmY) hQ_ne -
          Finsupp.single (ptPlace (goldBasePt ℚ 3)) 1) := by
      have hdf : divFuncRaw f = divHom 1 (goldLine 3) (goldLine_ne_zero 3) -
          divHom 1 (mapV 1 (algebraMap ℤ ℚ) LxmY) hQ_ne := by
        ext v; simp only [f, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
      change RLineF ℚ 0 - RLineF ℚ 3 + divFuncRaw f = _; simp only [RLineF, hdf]; abel
    rw [hmove_val f _ _ (RLineF_nonneg 0) hR_nn hmv
      (RLineQ_not_mem_red 3 0 3 zmod3_2_ne) (RLineQ_not_mem_red 3 0 0 trivial)
      (not_mem_redDiv_RLine_base 3 h3_ne hQ_ne 3 (by
        have hm3 : mapV 1 (Int.castRingHom (ZMod 3)) LxmY = linFormV1 1 (-1) (-(1 + -1)) := by
          rw [mapV_linFormV1]; simp
        rw [divHom_congr_eq 1 hm3 _ (hm3 ▸ h3_ne)]
        exact divHom_lin_at_P4_eq_one 1 (-1) (by ring_nf; exact one_ne_zero) _))
      (not_mem_redDiv_RLine_of_eval_ne 3 h3_ne hQ_ne 3 0 (by decide)
        (by rw [mapV_linFormV1, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; simp))]
    have ho4 : ordAt (ptPlace (P4_pt ℚ)) f = 0 := by
      rw [ordAt_div]
      have h1 := divHom_lin_at_P4_eq_one (F := ℚ) 1 1 (by norm_num) (by
        have := goldLine_ne_zero (F := ℚ) 3; rw [goldLine_eq 3] at this; convert this; norm_num)
      have h2 := divHom_lin_at_P4_eq_one (F := ℚ) 1 (-1) (by norm_num) (by convert hQ_ne; rw [hmQ]; norm_num)
      have hH : H_Z ℚ (ptPlace (P4_pt ℚ)) = 0 := by
        change H_Z ℚ (ptPlace (mkAffPt (1 : ℚ) 1 (by unfold qfPoly; ring))) = 0
        rw [ptPlace_mkAffPt]; exact H_Z_apply_fin _
      simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, hH, smul_zero, add_zero] at h1 h2
      have hu1 : toFuncFieldUnit 1 (goldLine (R := ℚ) 3) (goldLine_ne_zero 3) =
          toFuncFieldUnit 1 (linFormV1 1 1 (-(1 + 1))) (by have := goldLine_ne_zero (F := ℚ) 3; rw [goldLine_eq 3] at this; convert this; norm_num) := by
        ext; change toFuncField 1 (goldLine (R := ℚ) 3) = toFuncField 1 (linFormV1 1 1 (-(1 + 1))); rw [goldLine_eq 3]; norm_num
      have hu2 : toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ ℚ) LxmY) hQ_ne =
          toFuncFieldUnit 1 (linFormV1 1 (-1) (-(1 + -1))) (by convert hQ_ne; rw [hmQ]; norm_num) := by
        ext; change toFuncField 1 (mapV 1 (algebraMap ℤ ℚ) LxmY) = toFuncField 1 (linFormV1 1 (-1) (-(1 + -1))); rw [hmQ]; norm_num
      rw [hu1, hu2, h1, h2, sub_self]
    have ho0 : ordAt (ptPlace (P0_pt ℚ)) f = 0 := by
      rw [ptPlace_P0, ordAt_div]
      change (infEmb ℚ .P0 (toFuncField 1 (goldLine 3))).order -
        (infEmb ℚ .P0 (toFuncField 1 (mapV 1 (algebraMap ℤ ℚ) LxmY))).order = 0
      rw [goldLine_eq 3, hmQ, ordAt_P0_lin_x, ordAt_P0_lin_x, sub_self]
    have hv4 : normRes (ptPlace (P4_pt ℚ)) f.val = 3 := by
      have hf_eq : f = toFuncFieldUnit 1 (goldLine (R := ℚ) 3) (goldLine_ne_zero 3) /
          toFuncFieldUnit 1 (linFormV1 1 (-1) 0) (hmQ ▸ hQ_ne) := by
        ext; simp only [f, Units.val_div_eq_div_val, toFuncFieldUnit, Units.val_mk0, hmQ]
      rw [hf_eq]; exact normRes_P4_M4_div_XmY (goldLine_ne_zero 3) (hmQ ▸ hQ_ne)
    have hv0 : normRes (ptPlace (P0_pt ℚ)) f.val = 1 := by
      change normRes (ptPlace (P0_pt ℚ))
        (toFuncField 1 (goldLine 3) / toFuncField 1 (mapV 1 (algebraMap ℤ ℚ) LxmY)) = 1
      rw [P0_pt, normRes_ptPlace_divHomRatio _ _ _ _ (by rw [hmQ, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num),
        goldLine_eq 3, hmQ, evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring),
        evalV_linFormV1 _ _ _ _ _ _ (by unfold qfPoly; ring)]; norm_num
    rw [evalDiv_basisDiv0Q_of_normRes 2 f 3 1 ho4 ho0 hv4 hv0, div_one]
    have : padicValRat 3 (3 : ℚ) = 1 := by simpa using padicValRat.self (p := 3) (by decide : 1 < 3)
    simp [inter3_W, this]
  | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 =>
    exact hzero_of_disj (disj_redAbs_of_R_avoid 3 _ (RLineF ℚ 0) (RLineF ℚ _) (RLineF_nonneg 0) (RLineF_nonneg _)
      (RLineQ_not_mem_red 3 0 _ (by first | exact trivial | exact zmod3_2_ne)) (RLineQ_not_mem_red 3 0 0 trivial)
      (RLineQ_not_mem_red 3 _ _ (by first | exact trivial | exact zmod3_2_ne)) (RLineQ_not_mem_red 3 _ 0 trivial))

private lemma interGood_basis_WBasis (q : ℕ) [Fact q.Prime] [Fact ((13 : ZMod q) ≠ 0)]
    (i k : Fin 3) :
    interGood q (basisDiv0Q i) (WBasisQ k) =
      if q = 2 then inter2_W i k else if q = 3 then inter3_W i k else 0 := by
  have hq2_iff : (2 : ZMod q) = 0 ↔ q = 2 := by
    rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) from rfl, ZMod.natCast_eq_zero_iff]
    exact ⟨fun hd => (Nat.prime_two.eq_one_or_self_of_dvd q hd).resolve_left (Fact.out : q.Prime).ne_one,
      fun h => by subst h; exact dvd_refl 2⟩
  have hq3_iff : (3 : ZMod q) = 0 ↔ q = 3 := by
    rw [show (3 : ZMod q) = ((3 : ℕ) : ZMod q) from rfl, ZMod.natCast_eq_zero_iff]
    exact ⟨fun hd => (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left (Fact.out : q.Prime).ne_one,
      fun h => by subst h; exact dvd_refl 3⟩
  by_cases hq2 : q = 2
  · subst hq2; simp only [↓reduceIte]; exact interGood_basis_WBasis_q2 i k
  · by_cases hq3 : q = 3
    · subst hq3; simp only [hq2, ↓reduceIte]; exact interGood_basis_WBasis_q3 i k
    · simp only [hq2, hq3, ↓reduceIte]
      have h2ne : (2 : ZMod q) ≠ 0 := fun h => hq2 (hq2_iff.mp h)
      have h3ne : (3 : ZMod q) ≠ 0 := fun h => hq3 (hq3_iff.mp h)
      exact interGood_eq_zero_of_disj_redAbs q (disj_redAbs_of_R_avoid q i (RLineF ℚ 0) (RLineF ℚ k.succ)
        (RLineF_nonneg 0) (RLineF_nonneg k.succ)
        (RLineQ_not_mem_red q 0 i.succ (by fin_cases i <;> first | exact trivial | exact h2ne))
        (RLineQ_not_mem_red q 0 0 trivial)
        (RLineQ_not_mem_red q k.succ i.succ (by fin_cases k <;> fin_cases i <;> first | exact trivial | exact h2ne | exact h3ne))
        (RLineQ_not_mem_red q k.succ 0 (by fin_cases k <;> exact trivial))).symm

theorem hAwaySum_basis_WBasis (i k : Fin 3) :
    hAwaySum (basisDiv0Q i) (WBasisQ k) =
      (inter2_W i k : ℤ_[7]) * log7 (2 : ℚ_[7]) + (inter3_W i k : ℤ_[7]) * log7 (3 : ℚ_[7]) := by
  rw [hAwaySum_eq_hAwayFin (disjoint_basisDiv0Q_WBasisQ i k) (B := 3) (fun q hq => by
    unfold interGoodSafe; split_ifs with hp
    · have : Fact q.Prime := ⟨hp.1⟩
      have : Fact ((13 : ZMod q) ≠ 0) := ⟨fun h0 => by
        have hd := (ZMod.natCast_eq_zero_iff 13 q).mp h0
        rcases (by decide : Nat.Prime 13).eq_one_or_self_of_dvd q hd with h1 | h13
        · exact hp.1.ne_one h1
        · exact hp.2.2 h13⟩
      rw [interGood_basis_WBasis q i k]; simp [show q ≠ 2 by omega, show q ≠ 3 by omega]
    · rfl)]
  unfold hAwayFin
  rw [inter13_basis_WBasis i k, Int.cast_zero, zero_mul, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : interGoodSafe 0 (basisDiv0Q i) (WBasisQ k) = 0 := by unfold interGoodSafe; split_ifs with h; exact absurd h.1 (by decide); rfl
  have h1 : interGoodSafe 1 (basisDiv0Q i) (WBasisQ k) = 0 := by unfold interGoodSafe; split_ifs with h; exact absurd h.1 (by decide); rfl
  have h2 : interGoodSafe 2 (basisDiv0Q i) (WBasisQ k) = inter2_W i k := by
    unfold interGoodSafe; split_ifs with h
    · have := prime2_fact; have := zmod2_13_fact
      rw [interGood_basis_WBasis 2 i k]; simp
    · exact absurd ⟨by decide, by decide, by decide⟩ h
  have h3 : interGoodSafe 3 (basisDiv0Q i) (WBasisQ k) = inter3_W i k := by
    unfold interGoodSafe; split_ifs with h
    · have := prime3_fact; have := zmod3_13_fact
      rw [interGood_basis_WBasis 3 i k]; simp
    · exact absurd ⟨by decide, by decide, by decide⟩ h
  rw [h0, h1, h2, h3]; simp

/-! ## Section 2: All 11 Base Heights `baseHeightW5` and `toZModPow5_h7LocQ7_base_WBasis` -/

/-- Exact mod-`7^5` base heights `h7LocQ7 (diskParamPt Q 0 - P_0) (WBasisQ7 k)` for ALL 11 disks! -/
def baseHeightW5 : Disk11 → Fin 3 → ZMod (7 ^ 5)
  | .P0 => ![0, 0, 0]
  | .P1 => ![11494, 2254, 7196]
  | .P2 => ![2254, 4221, 13440]
  | .P3 => ![4095, 7035, 13181]
  | .P4 => ![959, 11536, 1134]
  | .P5 => ![12495, 553, 7791]
  | .P6 => ![5334, 5173, 11557]
  | .V0 => ![12271, 1316, 6468]
  | .V1 => ![3808, 16632, 7021]
  | .V2 => ![3395, 1498, 3010]
  | .V3 => ![10486, 7686, 3395]

/-- Degree-0 divisor `[diskParamPt Q 0] - [P_0]` over `ℚ_[7]`. -/
noncomputable def baseDiv0Q7 (Q : Disk11) : Div0 ℚ_[7] :=
  ⟨Finsupp.single (ptPlace (diskParamPt Q 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1, by
    change degDiv _ = 0
    rw [map_sub, degDiv_single, degDiv_single, placeDeg_ptPlace,
      ← ptPlace_P0, placeDeg_ptPlace, sub_self]⟩

private lemma not_mem_RLineQ7_diskParamPt (Q : Disk11) (n : ℤ_[7]) (l : Fin 4) :
    ptPlace (diskParamPt Q n) ∉ (RLineF ℚ_[7] l).support := fun hmem => by
  have hle : Finsupp.single (ptPlace (diskParamPt Q n)) (1 : ℤ) ≤ RLineF ℚ_[7] l := by
    intro v
    by_cases hv : v = ptPlace (diskParamPt Q n)
    · rw [hv]; have h1 : 0 ≤ RLineF ℚ_[7] l (ptPlace (diskParamPt Q n)) := RLineF_nonneg l _
      have h2 : RLineF ℚ_[7] l (ptPlace (diskParamPt Q n)) ≠ 0 := Finsupp.mem_support_iff.mp hmem
      rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hv]; exact RLineF_nonneg l v
  have hm : 0 ≤ redDiv7 (RLineF ℚ_[7] l - Finsupp.single (ptPlace (diskParamPt Q n)) 1) (ptPlace (diskPt7 Q)) :=
    redDiv7_nonneg (sub_nonneg.mpr hle) (ptPlace (diskPt7 Q))
  rw [map_sub, Finsupp.sub_apply, redDiv7_ptPlace, redPt7_diskParamPt,
    Finsupp.single_eq_same, redDiv7_RLineQ7_disk_eq_zero l Q] at hm; omega

theorem disjoint_baseDiv0Q7_WBasisQ7 (Q : Disk11) (k : Fin 3) :
    Disjoint (baseDiv0Q7 Q).1.support (WBasisQ7 k).1.support := by
  rw [Finset.disjoint_left]; intro v hv1 hv2
  rcases Finset.mem_union.mp (Finsupp.support_sub hv1) with hQ | h0
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hQ)] at hv2
    rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with hL0 | hMk
    · exact not_mem_RLineQ7_diskParamPt Q 0 0 hL0
    · exact not_mem_RLineQ7_diskParamPt Q 0 k.succ hMk
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h0), ← ptPlace_diskParamPt_inf .P0] at hv2
    rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with hL0 | hMk
    · exact not_mem_RLineQ7_diskParamPt .P0 0 0 hL0
    · exact not_mem_RLineQ7_diskParamPt .P0 0 k.succ hMk

theorem disjoint_tinyDiv1_WBasisQ7 (Q : Disk11) (m : ℤ_[7]) (k : Fin 3) :
    Disjoint (tinyDiv [(Q, m, 0)]).support (WBasisQ7 k).1.support := by
  rw [Finset.disjoint_left]; intro v hv1 hv2
  have hvQ : v = ptPlace (diskParamPt Q m) ∨ v = ptPlace (diskParamPt Q 0) := by
    by_contra hnot; push Not at hnot; rw [Finsupp.mem_support_iff] at hv1; apply hv1
    simp only [tinyDiv, add_zero, Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1,
      Finsupp.single_eq_of_ne hnot.2, sub_self]
  rcases hvQ with rfl | rfl <;> rcases Finset.mem_union.mp (Finsupp.support_sub hv2) with h0 | hk
  · exact not_mem_RLineQ7_diskParamPt Q m 0 h0
  · exact not_mem_RLineQ7_diskParamPt Q m k.succ hk
  · exact not_mem_RLineQ7_diskParamPt Q 0 0 h0
  · exact not_mem_RLineQ7_diskParamPt Q 0 k.succ hk

theorem diskParamPt_rat_eq (Q : Disk11) :
    match Q with
    | .P0 => diskParamPt .P0 0 = P0_pt ℚ_[7]
    | .P1 => diskParamPt .P1 0 = P1_pt ℚ_[7]
    | .P2 => diskParamPt .P2 0 = P2_pt ℚ_[7]
    | .P3 => diskParamPt .P3 0 = P3_pt ℚ_[7]
    | .P4 => diskParamPt .P4 0 = P4_pt ℚ_[7]
    | .P5 => diskParamPt .P5 0 = P5_pt ℚ_[7]
    | .P6 => diskParamPt .P6 0 = P6_pt ℚ_[7]
    | _ => True := by
  have hev0 : ∀ f : PowerSeries ℤ_[7],
      evalPS (7 * (0 : ℤ_[7])) (dvd_mul_right 7 0) f = PowerSeries.coeff 0 f := fun f => by
    change evalPSFun (7 * 0) f = _; rw [mul_zero, evalPSFun_zero_arg, PowerSeries.coeff_zero_eq_constantCoeff]
  cases Q <;> try exact trivial
  · exact ptPlace_injective ℚ_[7] (by
      change ptPlace (diskParamPt (infPlaceToDisk .P0) 0) = _
      rw [ptPlace_diskParamPt_inf, ptPlace_P0])
  · exact (basisPtQ7_eq_diskParamPt 0).symm
  · exact (basisPtQ7_eq_diskParamPt 1).symm
  · unfold diskParamPt P3_pt; rw [mkPt_eq_iff]
    refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩ <;>
      (simp only [one_mul, diskParam, DiskSpec.param, hev0];
       first | rw [(diskSpec .P3).coeff0_coords.1] | rw [(diskSpec .P3).coeff0_coords.2.1] | rw [(diskSpec .P3).coeff0_coords.2.2];
       simp [diskSpec])
  · exact (basisPtQ7_eq_diskParamPt 2).symm
  · unfold diskParamPt P5_pt; rw [mkPt_eq_iff]
    refine ⟨1, one_ne_zero, ?_, ?_, ?_⟩ <;>
      (simp only [one_mul, diskParam, DiskSpec.param, hev0];
       first | rw [(diskSpec .P5).coeff0_coords.1] | rw [(diskSpec .P5).coeff0_coords.2.1] | rw [(diskSpec .P5).coeff0_coords.2.2];
       simp [diskSpec])
  · exact diskParamPt_P6_zero

private lemma toZModPow5_baseHeightW_P124 (i k : Fin 3) :
    PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 (basisDisk i)) (WBasisQ7 k)) =
      baseHeightW5 (basisDisk i) k := by
  have hsm : SmoothAt13 (basisDiv0Q i).1 := by
    intro hmem
    rcases Finset.mem_union.mp (redPts13_sub_subset _ _ hmem) with h1 | h2
    · exact smoothAt13_ratPt (goldBasePt ℚ i.succ) h1
    · exact smoothAt13_ratPt (P0_pt ℚ) h2
  have hglob := hGlob_eq_decomp hsm (disjoint_basisDiv0Q_WBasisQ i k)
  have hmkL : ∀ r : Fin 3, mkPic0 (basisDiv0Q r).1 (basisDiv0Q r).2 = mwBasis r := fun r => by
    fin_cases r <;> simp only [basisDiv0Q, goldBasePt, mwBasis, D1_pic0, D2_pic0, D4_pic0, jEmb, ptPlace_P0] <;> rfl
  have hmkR : mkPic0 (WBasisQ k).1 (WBasisQ k).2 = mwBasis k := by
    have hW : (WBasisQ k).1 - (basisDiv0Q k).1 = divFuncRaw (uGoldRatioF ℚ k) := by
      have hdiv : divFuncRaw (uGoldRatioF ℚ k) =
          divHom 1 (goldLine 0) (goldLine_ne_zero 0) - divHom 1 (goldLine k.succ) (goldLine_ne_zero k.succ) := by
        ext v; simp only [uGoldRatioF, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
      change (RLineF ℚ 0 - RLineF ℚ k.succ) - _ = _; rw [RLineF, RLineF, hdiv]; dsimp only [basisDiv0Q, goldBasePt]; abel
    rw [(mkPic0_eq_iff (WBasisQ k).2 (basisDiv0Q k).2).mpr ⟨uGoldRatioF ℚ k, hW.symm⟩]; exact hmkL k
  have hbase_eq : baseDiv0Q7 (basisDisk i) = basisDiv0Q7 i :=
    Subtype.ext (by simp [baseDiv0Q7, basisDiv0Q7, basisPtQ7_eq_diskParamPt])
  have h7_eq : h7Loc (basisDiv0Q i) (WBasisQ k) = h7LocQ7 (baseDiv0Q7 (basisDisk i)) (WBasisQ7 k) := by
    change h7LocQ7 (mapDiv0Q7 (basisDiv0Q i)) (mapDiv0Q7 (WBasisQ k)) = _
    rw [mapDiv0Q7_basisDiv0Q, mapDiv0Q7_WBasisQ, hbase_eq]
  rw [hmkL i, hmkR, h7_eq, hAwaySum_basis_WBasis i k] at hglob
  have hG5 : PadicInt.toZModPow 5 (hGlob (mwBasis i) (mwBasis k)) = Gmat i k := by
    simpa [trueGmat, RingHom.mapMatrix_apply, Matrix.map_apply] using congrFun (congrFun toZModPow5_trueGmat i) k
  have h5 := congrArg (PadicInt.toZModPow 5) hglob
  rw [hG5, map_add, map_neg, map_add, map_mul, map_mul, map_intCast, map_intCast,
    toZModPow5_log7_two, toZModPow5_log7_three] at h5
  have hsol : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 (basisDisk i)) (WBasisQ7 k)) =
      -Gmat i k + (inter2_W i k : ZMod (7 ^ 5)) * 10570 + (inter3_W i k : ZMod (7 ^ 5)) * 15295 := by
    linear_combination h5
  rw [hsol]; fin_cases i <;> fin_cases k <;> decide +kernel

private lemma h7LocQ7_linRatio_mod5 (a b c : ℤ) (A5 : List ℕ) (k : Fin 3)
    (hA5_eq : linFormV1 (a : ZMod (7 ^ 5)) (b : ZMod (7 ^ 5)) (c : ZMod (7 ^ 5)) =
      vecOfFin 1 fun j => (A5.getD j.1 0 : ZMod (7 ^ 5)))
    (huA0 : mod5To7 (quotMulMat (goldCubicP5 0) (evalVdList_quot 1 (goldCubicP5 0) A5 (goldCubicX5 0) (goldCubicY5 0) quotOne)).det ≠ 0)
    (huAk : mod5To7 (quotMulMat (goldCubicP5 k.succ) (evalVdList_quot 1 (goldCubicP5 k.succ) A5 (goldCubicX5 k.succ) (goldCubicY5 k.succ) quotOne)).det ≠ 0)
    (hAQ_ne : linFormV1 (a : ℚ_[7]) (b : ℚ_[7]) (c : ℚ_[7]) ≠ 0)
    (hBQ_ne : linFormV1 (0 : ℚ_[7]) 0 1 ≠ 0) :
    let u := toFuncFieldUnit 1 (linFormV1 (a : ℚ_[7]) (b : ℚ_[7]) (c : ℚ_[7])) hAQ_ne /
             toFuncFieldUnit 1 (linFormV1 (0 : ℚ_[7]) 0 1) hBQ_ne
    PadicInt.toZModPow 5 (h7LocQ7 (divFunc u) (WBasisQ7 k)) = log7RatioW5 1 A5 [0, 0, 1] k := by
  intro u
  let AZ : Stage2.V 1 ℤ_[7] := linFormV1 (a : ℤ_[7]) (b : ℤ_[7]) (c : ℤ_[7])
  let BZ : Stage2.V 1 ℤ_[7] := linFormV1 0 0 1
  have hAQ : mapV 1 (algebraMap ℤ_[7] ℚ_[7]) AZ = linFormV1 (a : ℚ_[7]) (b : ℚ_[7]) (c : ℚ_[7]) := by
    rw [mapV_linFormV1, map_intCast, map_intCast, map_intCast]
  have hBQ : mapV 1 (algebraMap ℤ_[7] ℚ_[7]) BZ = linFormV1 0 0 1 := by
    rw [mapV_linFormV1, map_zero, map_one]
  have hA5 : ∀ i : Fin (reducedMonList 1).length,
      PadicInt.toZModPow 5 (finOfVec 1 AZ i) = (A5.getD i.1 0 : ZMod (7 ^ 5)) := fun i => by
    have h : mapV 1 (PadicInt.toZModPow 5) AZ = vecOfFin 1 fun j => (A5.getD j.1 0 : ZMod (7 ^ 5)) := by
      rw [mapV_linFormV1, map_intCast, map_intCast, map_intCast]; exact hA5_eq
    simpa [mapV, finOfVec, vecOfFin] using congrFun h ((reducedMonEquivFin 1).symm i)
  have hB5 : ∀ i : Fin (reducedMonList 1).length,
      PadicInt.toZModPow 5 (finOfVec 1 BZ i) = (([0, 0, 1] : List ℕ).getD i.1 0 : ZMod (7 ^ 5)) := fun i => by
    have h : mapV 1 (PadicInt.toZModPow 5) BZ = vecOfFin 1 fun j => (([0, 0, 1] : List ℕ).getD j.1 0 : ZMod (7 ^ 5)) := by
      rw [mapV_linFormV1, map_zero, map_one]; decide +kernel
    simpa [mapV, finOfVec, vecOfFin] using congrFun h ((reducedMonEquivFin 1).symm i)
  obtain ⟨hdisj, hlog⟩ := toZModPow5_log7_evalDiv_WBasisQ7 hA5 hB5 k huA0 (by decide +kernel)
    huAk (by fin_cases k <;> decide +kernel) (hAQ.symm ▸ hAQ_ne) (hBQ.symm ▸ hBQ_ne)
  have hu_eq : u = toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ_[7] ℚ_[7]) AZ) (hAQ.symm ▸ hAQ_ne) /
      toFuncFieldUnit 1 (mapV 1 (algebraMap ℤ_[7] ℚ_[7]) BZ) (hBQ.symm ▸ hBQ_ne) := by
    ext; simp [u, hAQ, hBQ]
  rw [hu_eq, h7LocQ7_divFunc _ (WBasisQ7 k) hdisj, hlog]

private lemma toZModPow5_baseHeightW_P536 (Q : Disk11) (hQ : Q = .P5 ∨ Q = .P3 ∨ Q = .P6) (k : Fin 3) :
    PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 Q) (WBasisQ7 k)) = baseHeightW5 Q k := by
  have hP0_map : mapDiv ratToQ7 (Finsupp.single (ptPlace (P0_pt ℚ)) (1 : ℤ)) =
      Finsupp.single (Stage2.Place.inf .P0) 1 := by
    rw [mapDiv_ptPlace, mapPt_P0, ptPlace_P0]
  have hmap_pt : ∀ (D : Disk11) (P : QfPoint ℚ), mapPt ratToQ7 P = diskParamPt D 0 →
      mapDiv ratToQ7 (Finsupp.single (ptPlace P) 1) = Finsupp.single (ptPlace (diskParamPt D 0)) 1 := fun D P hP => by
    rw [mapDiv_ptPlace, hP]
  have h1m : mapPt ratToQ7 (P1_pt ℚ) = diskParamPt .P1 0 := by rw [diskParamPt_rat_eq .P1, mapPt_P1]
  have h2m : mapPt ratToQ7 (P2_pt ℚ) = diskParamPt .P2 0 := by rw [diskParamPt_rat_eq .P2, mapPt_P2]
  have h3m : mapPt ratToQ7 (P3_pt ℚ) = diskParamPt .P3 0 := by rw [diskParamPt_rat_eq .P3, mapPt_P3]
  have h4m : mapPt ratToQ7 (P4_pt ℚ) = diskParamPt .P4 0 := by rw [diskParamPt_rat_eq .P4, mapPt_P4]
  have h5m : mapPt ratToQ7 (P5_pt ℚ) = diskParamPt .P5 0 := by rw [diskParamPt_rat_eq .P5, mapPt_P5]
  have h6m : mapPt ratToQ7 (P6_pt ℚ) = diskParamPt .P6 0 := by rw [diskParamPt_rat_eq .P6, mapPt_P6]
  have hHZ_map : mapDiv ratToQ7 (H_Z ℚ) = (2 : ℤ) • Finsupp.single (Stage2.Place.inf .P0) 1 +
      Finsupp.single (ptPlace (diskParamPt .P1 0)) 1 + Finsupp.single (ptPlace (diskParamPt .P2 0)) 1 := by
    rw [H_Z, ← ptPlace_P0, ← ptPlace_P1, ← ptPlace_P2]
    simp only [map_add, map_nsmul, hP0_map, hmap_pt .P1 _ h1m, hmap_pt .P2 _ h2m]
    ext v; simp
  have hd := fun D => disjoint_baseDiv0Q7_WBasisQ7 D k
  have hda : ∀ {A B : Div0 ℚ_[7]}, Disjoint A.1.support (WBasisQ7 k).1.support →
      Disjoint B.1.support (WBasisQ7 k).1.support → Disjoint (A + B).1.support (WBasisQ7 k).1.support :=
    fun hA hB => Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨hA, hB⟩)
  have hds : ∀ {A B : Div0 ℚ_[7]}, Disjoint A.1.support (WBasisQ7 k).1.support →
      Disjoint B.1.support (WBasisQ7 k).1.support → Disjoint (A - B).1.support (WBasisQ7 k).1.support :=
    fun hA hB => Disjoint.mono_left Finsupp.support_sub (Finset.disjoint_union_left.mpr ⟨hA, hB⟩)
  have hP1 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P1) (WBasisQ7 k)) = baseHeightW5 .P1 k := toZModPow5_baseHeightW_P124 0 k
  have hP2 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P2) (WBasisQ7 k)) = baseHeightW5 .P2 k := toZModPow5_baseHeightW_P124 1 k
  have hP4 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P4) (WBasisQ7 k)) = baseHeightW5 .P4 k := toZModPow5_baseHeightW_P124 2 k
  have hP5 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 k)) = baseHeightW5 .P5 k := by
    let AZ : Stage2.V 2 ℤ_[7] := monToV 2 0 2 0 - monToV 2 1 0 1
    let BZ : Stage2.V 2 ℤ_[7] := monToV 2 0 0 2
    have hAQ : mapV 2 (algebraMap ℤ_[7] ℚ_[7]) AZ = mapV 2 ratToQ7 certConicY2mXZ_V2 := by
      simp [AZ, certConicY2mXZ_V2, mapV_sub, mapV_monToV]
    have hBQ : mapV 2 (algebraMap ℤ_[7] ℚ_[7]) BZ = monToV 2 0 0 2 := by simp [BZ, mapV_monToV]
    have hAQ_ne : mapV 2 (algebraMap ℤ_[7] ℚ_[7]) AZ ≠ 0 := fun h0 => by
      have h : evalV 2 (mapV 2 (algebraMap ℤ_[7] ℚ_[7]) AZ) 1 0 1 = -1 := by
        have hm : mapV 2 (algebraMap ℤ_[7] ℚ_[7]) AZ = monToV 2 0 2 0 + (-monToV 2 1 0 1) := by
          dsimp only [AZ]; rw [mapV_sub, mapV_monToV, mapV_monToV, sub_eq_add_neg]
        rw [hm, evalV_add, show evalV 2 (-monToV 2 1 0 1) (1 : ℚ_[7]) 0 1 =
            -evalV 2 (monToV 2 1 0 1) (1 : ℚ_[7]) 0 1 by simp [evalV],
          evalV_monToV (by decide) 1 0 1 (by unfold qfPoly; ring),
          evalV_monToV (by decide) 1 0 1 (by unfold qfPoly; ring)]; ring
      rw [h0, evalV_zero] at h; norm_num at h
    have hBQ_ne : mapV 2 (algebraMap ℤ_[7] ℚ_[7]) BZ ≠ 0 := fun h0 => by
      have h := evalV_monToV (R := ℚ_[7]) (by decide : 0 + 0 + 2 = 2) 1 0 1 (by unfold qfPoly; ring)
      rw [← hBQ, h0, evalV_zero] at h; norm_num at h
    let u := toFuncFieldUnit 2 (mapV 2 (algebraMap ℤ_[7] ℚ_[7]) AZ) hAQ_ne /
             toFuncFieldUnit 2 (mapV 2 (algebraMap ℤ_[7] ℚ_[7]) BZ) hBQ_ne
    have hB1 : toFuncFieldUnit 2 (mapV 2 (algebraMap ℤ_[7] ℚ_[7]) BZ) hBQ_ne = 1 := by
      ext; rw [toFuncFieldUnit, Units.val_mk0, Units.val_one, hBQ, toFuncField_eq_evalV,
        mapV_monToV, evalV_monToV (by decide : 0 + 0 + 2 = 2) _ _ _ (qfPoly_affXK_affYK ℚ_[7])]; ring
    have hsum_eq : divFunc u =
        baseDiv0Q7 .P5 + ((baseDiv0Q7 .P4 + baseDiv0Q7 .P4) + (baseDiv0Q7 .P4 + baseDiv0Q7 .P4)) -
        (baseDiv0Q7 .P1 + baseDiv0Q7 .P1) - (baseDiv0Q7 .P2 + baseDiv0Q7 .P2) := by
      apply Subtype.ext; change divFuncRaw u = _
      have h1 : divFuncRaw u = divHom 2 (mapV 2 ratToQ7 certConicY2mXZ_V2) (hAQ ▸ hAQ_ne) -
          (2 : ℕ) • H_Z ℚ_[7] := by
        have hu1 : u = toFuncFieldUnit 2 (mapV 2 (algebraMap ℤ_[7] ℚ_[7]) AZ) hAQ_ne := by
          dsimp only [u]; rw [div_eq_mul_inv, hB1, inv_one, mul_one]
        rw [hu1, ← divHom_congr_eq 2 hAQ hAQ_ne (hAQ ▸ hAQ_ne)]
        ext v; simp only [divHom, Finsupp.sub_apply, Finsupp.add_apply]; ring
      have hC_ne : certConicY2mXZ_V2 ≠ 0 := fun h0 => hAQ_ne (by rw [hAQ, h0]; ext m; simp [mapV])
      rw [h1, ← mapDiv_divHom ratToQ7 _ hC_ne, divHom_certConicY2mXZ, map_add, map_add, map_zsmul, map_zsmul,
        hP0_map, hmap_pt .P4 _ h4m, hmap_pt .P5 _ h5m]
      have hHZ : H_Z ℚ_[7] = (2 : ℤ) • Finsupp.single (Stage2.Place.inf .P0) 1 +
          Finsupp.single (ptPlace (diskParamPt .P1 0)) 1 + Finsupp.single (ptPlace (diskParamPt .P2 0)) 1 := by
        rw [H_Z, ← ptPlace_diskParamPt_inf .P1, ← ptPlace_diskParamPt_inf .P2]; rfl
      rw [hHZ]; ext v
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, baseDiv0Q7, Finsupp.add_apply, Finsupp.sub_apply,
        Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul]; ring
    have hA5 : ∀ i : Fin (reducedMonList 2).length,
        PadicInt.toZModPow 5 (finOfVec 2 AZ i) = (([0, 0, 16806, 1, 0, 0] : List ℕ).getD i.1 0 : ZMod (7 ^ 5)) := fun i => by
      have h : mapV 2 (PadicInt.toZModPow 5) AZ = vecOfFin 2 fun j => (([0, 0, 16806, 1, 0, 0] : List ℕ).getD j.1 0 : ZMod (7 ^ 5)) := by
        rw [show mapV 2 (PadicInt.toZModPow 5) AZ = monToV 2 0 2 0 - monToV 2 1 0 1 by simp [AZ, mapV_sub, mapV_monToV]]
        decide +kernel
      simpa [mapV, finOfVec, vecOfFin] using congrFun h ((reducedMonEquivFin 2).symm i)
    have hB5 : ∀ i : Fin (reducedMonList 2).length,
        PadicInt.toZModPow 5 (finOfVec 2 BZ i) = (([0, 0, 0, 0, 0, 1] : List ℕ).getD i.1 0 : ZMod (7 ^ 5)) := fun i => by
      have h : mapV 2 (PadicInt.toZModPow 5) BZ = vecOfFin 2 fun j => (([0, 0, 0, 0, 0, 1] : List ℕ).getD j.1 0 : ZMod (7 ^ 5)) := by
        rw [show mapV 2 (PadicInt.toZModPow 5) BZ = monToV 2 0 0 2 by simp [BZ, mapV_monToV]]; decide +kernel
      simpa [mapV, finOfVec, vecOfFin] using congrFun h ((reducedMonEquivFin 2).symm i)
    obtain ⟨hdisj_u, hlog_u⟩ := toZModPow5_log7_evalDiv_WBasisQ7 hA5 hB5 k
      (by decide +kernel) (by decide +kernel) (by fin_cases k <;> decide +kernel) (by fin_cases k <;> decide +kernel) hAQ_ne hBQ_ne
    have hp := congrArg (fun D => PadicInt.toZModPow 5 (h7LocQ7 D (WBasisQ7 k))) hsum_eq
    rw [h7LocQ7_divFunc u (WBasisQ7 k) hdisj_u, hlog_u,
      h7LocQ7_sub_left (hds (hda (hd .P5) (hda (hda (hd .P4) (hd .P4)) (hda (hd .P4) (hd .P4)))) (hda (hd .P1) (hd .P1))) (hda (hd .P2) (hd .P2)),
      h7LocQ7_sub_left (hda (hd .P5) (hda (hda (hd .P4) (hd .P4)) (hda (hd .P4) (hd .P4)))) (hda (hd .P1) (hd .P1)),
      h7LocQ7_add_left (hd .P5) (hda (hda (hd .P4) (hd .P4)) (hda (hd .P4) (hd .P4))),
      h7LocQ7_add_left (hda (hd .P4) (hd .P4)) (hda (hd .P4) (hd .P4)),
      h7LocQ7_add_left (hd .P4) (hd .P4), h7LocQ7_add_left (hd .P1) (hd .P1), h7LocQ7_add_left (hd .P2) (hd .P2)] at hp
    simp only [map_sub, map_add, hP1, hP2, hP4] at hp
    have hsol : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 k)) =
        log7RatioW5 2 [0, 0, 16806, 1, 0, 0] [0, 0, 0, 0, 0, 1] k -
        4 * baseHeightW5 .P4 k + 2 * baseHeightW5 .P1 k + 2 * baseHeightW5 .P2 k := by linear_combination -hp
    rw [hsol]; fin_cases k <;> decide +kernel
  have hZ_ne : linFormV1 (0 : ℚ_[7]) 0 1 ≠ 0 := linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by norm_num : (0 : ℚ_[7]) * 1 + 0 * 0 + 1 * 1 ≠ 0)
  have hP3 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P3) (WBasisQ7 k)) = baseHeightW5 .P3 k := by
    have hA_ne : linFormV1 ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) ((-1 : ℤ) : ℚ_[7]) ≠ 0 :=
      linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by norm_num : ((1 : ℤ) : ℚ_[7]) * 1 + ((0 : ℤ) : ℚ_[7]) * 0 + ((-1 : ℤ) : ℚ_[7]) * 0 ≠ 0)
    let u := toFuncFieldUnit 1 (linFormV1 ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) ((-1 : ℤ) : ℚ_[7])) hA_ne /
             toFuncFieldUnit 1 (linFormV1 (0 : ℚ_[7]) 0 1) hZ_ne
    have hlog_u := h7LocQ7_linRatio_mod5 1 0 (-1) [1, 0, 16806] k (by decide +kernel)
      (by decide +kernel) (by fin_cases k <;> decide +kernel) hA_ne hZ_ne
    dsimp only at hlog_u
    have hsum_eq : divFunc u = baseDiv0Q7 .P3 + baseDiv0Q7 .P4 + baseDiv0Q7 .P5 - baseDiv0Q7 .P2 := by
      apply Subtype.ext; change divFuncRaw u = _
      have hAQ : linFormV1 ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) ((-1 : ℤ) : ℚ_[7]) = mapV 1 ratToQ7 certLineXmZ_V1 := by
        ext m; simp [certLineXmZ_V1, linFormV1, mapV, monToV, redMonCoeff]; split_ifs <;> simp
      have hBQ : linFormV1 (0 : ℚ_[7]) 0 1 = mapV 1 ratToQ7 certLineZ_V1 := by
        ext m; simp [certLineZ_V1, linFormV1, mapV, monToV, redMonCoeff]
      have h1 : divFuncRaw u = divHom 1 (mapV 1 ratToQ7 certLineXmZ_V1) (hAQ ▸ hA_ne) -
          divHom 1 (mapV 1 ratToQ7 certLineZ_V1) (hBQ ▸ hZ_ne) := by
        rw [← divHom_congr_eq 1 hAQ hA_ne (hAQ ▸ hA_ne), ← divHom_congr_eq 1 hBQ hZ_ne (hBQ ▸ hZ_ne)]
        ext v; simp only [u, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
      have hL1_ne : certLineXmZ_V1 ≠ 0 := fun h0 => hA_ne (by rw [hAQ, h0]; ext m; simp [mapV])
      have hLZ_ne : certLineZ_V1 ≠ 0 := fun h0 => hZ_ne (by rw [hBQ, h0]; ext m; simp [mapV])
      rw [h1, ← mapDiv_divHom ratToQ7 _ hL1_ne, ← mapDiv_divHom ratToQ7 _ hLZ_ne,
        divHom_certLineXmZ, divHom_certLineZ]
      simp only [map_add, hmap_pt .P1 _ h1m, hmap_pt .P3 _ h3m, hmap_pt .P4 _ h4m, hmap_pt .P5 _ h5m, hHZ_map]
      ext v; simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, baseDiv0Q7, Finsupp.add_apply, Finsupp.sub_apply,
        Finsupp.smul_apply, smul_eq_mul]; ring
    change PadicInt.toZModPow 5 (h7LocQ7 (divFunc u) (WBasisQ7 k)) = _ at hlog_u
    rw [hsum_eq, h7LocQ7_sub_left (hda (hda (hd .P3) (hd .P4)) (hd .P5)) (hd .P2),
      h7LocQ7_add_left (hda (hd .P3) (hd .P4)) (hd .P5), h7LocQ7_add_left (hd .P3) (hd .P4)] at hlog_u
    simp only [map_sub, map_add, hP2, hP4, hP5] at hlog_u
    have hsol : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P3) (WBasisQ7 k)) =
        log7RatioW5 1 [1, 0, 16806] [0, 0, 1] k - baseHeightW5 .P4 k - baseHeightW5 .P5 k + baseHeightW5 .P2 k := by linear_combination hlog_u
    rw [hsol]; fin_cases k <;> decide +kernel
  have hP6 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P6) (WBasisQ7 k)) = baseHeightW5 .P6 k := by
    have hA_ne : linFormV1 ((1 : ℤ) : ℚ_[7]) ((-1 : ℤ) : ℚ_[7]) ((-1 : ℤ) : ℚ_[7]) ≠ 0 :=
      linFormV1_ne_zero_of_eval (by unfold qfPoly; ring) (by norm_num : ((1 : ℤ) : ℚ_[7]) * 1 + ((-1 : ℤ) : ℚ_[7]) * 0 + ((-1 : ℤ) : ℚ_[7]) * 0 ≠ 0)
    let u := toFuncFieldUnit 1 (linFormV1 ((1 : ℤ) : ℚ_[7]) ((-1 : ℤ) : ℚ_[7]) ((-1 : ℤ) : ℚ_[7])) hA_ne /
             toFuncFieldUnit 1 (linFormV1 (0 : ℚ_[7]) 0 1) hZ_ne
    have hlog_u := h7LocQ7_linRatio_mod5 1 (-1) (-1) [1, 16806, 16806] k (by decide +kernel)
      (by decide +kernel) (by fin_cases k <;> decide +kernel) hA_ne hZ_ne
    dsimp only at hlog_u
    have hsum_eq : divFunc u = baseDiv0Q7 .P6 + baseDiv0Q7 .P3 + baseDiv0Q7 .P2 - baseDiv0Q7 .P1 := by
      apply Subtype.ext; change divFuncRaw u = _
      have hAQ : linFormV1 ((1 : ℤ) : ℚ_[7]) ((-1 : ℤ) : ℚ_[7]) ((-1 : ℤ) : ℚ_[7]) = mapV 1 ratToQ7 certLineXmYmZ_V1 := by
        ext m; simp [certLineXmYmZ_V1, linFormV1, mapV, monToV, redMonCoeff]; split_ifs <;> simp
      have hBQ : linFormV1 (0 : ℚ_[7]) 0 1 = mapV 1 ratToQ7 certLineZ_V1 := by
        ext m; simp [certLineZ_V1, linFormV1, mapV, monToV, redMonCoeff]
      have h1 : divFuncRaw u = divHom 1 (mapV 1 ratToQ7 certLineXmYmZ_V1) (hAQ ▸ hA_ne) -
          divHom 1 (mapV 1 ratToQ7 certLineZ_V1) (hBQ ▸ hZ_ne) := by
        rw [← divHom_congr_eq 1 hAQ hA_ne (hAQ ▸ hA_ne), ← divHom_congr_eq 1 hBQ hZ_ne (hBQ ▸ hZ_ne)]
        ext v; simp only [u, divHom, divFuncRaw_apply, ordAt_div, Finsupp.sub_apply, Finsupp.add_apply]; ring
      have hL2_ne : certLineXmYmZ_V1 ≠ 0 := fun h0 => hA_ne (by rw [hAQ, h0]; ext m; simp [mapV])
      have hLZ_ne : certLineZ_V1 ≠ 0 := fun h0 => hZ_ne (by rw [hBQ, h0]; ext m; simp [mapV])
      rw [h1, ← mapDiv_divHom ratToQ7 _ hL2_ne, ← mapDiv_divHom ratToQ7 _ hLZ_ne,
        divHom_certLineXmYmZ, divHom_certLineZ]
      simp only [map_add, map_zsmul, hmap_pt .P2 _ h2m, hmap_pt .P3 _ h3m, hmap_pt .P6 _ h6m, hHZ_map]
      ext v; simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, baseDiv0Q7, Finsupp.add_apply, Finsupp.sub_apply,
        Finsupp.smul_apply, smul_eq_mul]; ring
    change PadicInt.toZModPow 5 (h7LocQ7 (divFunc u) (WBasisQ7 k)) = _ at hlog_u
    rw [hsum_eq, h7LocQ7_sub_left (hda (hda (hd .P6) (hd .P3)) (hd .P2)) (hd .P1),
      h7LocQ7_add_left (hda (hd .P6) (hd .P3)) (hd .P2), h7LocQ7_add_left (hd .P6) (hd .P3)] at hlog_u
    simp only [map_sub, map_add, hP1, hP2, hP3] at hlog_u
    have hsol : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P6) (WBasisQ7 k)) =
        log7RatioW5 1 [1, 16806, 16806] [0, 0, 1] k - baseHeightW5 .P3 k - baseHeightW5 .P2 k + baseHeightW5 .P1 k := by linear_combination hlog_u
    rw [hsol]; fin_cases k <;> decide +kernel
  rcases hQ with rfl | rfl | rfl
  · exact hP5
  · exact hP3
  · exact hP6

private lemma h7TinyW5_eq_of_mod4 (k : Fin 3) (Q : Disk11) (m : ℤ_[7]) (c : ℕ)
    (hm : PadicInt.toZModPow 4 m = (c : ZMod (7 ^ 4))) :
    h7TinyW5 k Q (PadicInt.toZModPow 5 m) = h7TinyW5 k Q (c : ZMod (7 ^ 5)) := by
  have h7m : (7 : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 m = (7 : ZMod (7 ^ 5)) * (c : ZMod (7 ^ 5)) := by
    have hcast : ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4)) (PadicInt.toZModPow 5 m) =
        PadicInt.toZModPow 4 m :=
      congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow (p := 7) 4 5 (by omega))) m
    have hdiff0 : ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4))
        (PadicInt.toZModPow 5 m - (c : ZMod (7 ^ 5))) = 0 := by
      rw [map_sub, map_natCast, hcast, hm, sub_self]
    set d := PadicInt.toZModPow 5 m - (c : ZMod (7 ^ 5))
    have hd : (7 ^ 4 : ℕ) ∣ d.val := by
      rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (by decide : 7 ^ 4 ∣ 7 ^ 5) (ZMod (7 ^ 4))),
        ZMod.natCast_zmod_val]; exact hdiff0
    rcases hd with ⟨q, hq⟩
    have h0 : (7 : ZMod (7 ^ 5)) * d = 0 := by
      rw [← ZMod.natCast_zmod_val d, hq, Nat.cast_mul, ← mul_assoc,
        show (7 : ZMod (7 ^ 5)) * ((7 ^ 4 : ℕ) : ZMod (7 ^ 5)) = 0 by decide +kernel, zero_mul]
    dsimp only [d] at h0; linear_combination h0
  have hpow : ∀ n : ℕ, 1 ≤ n → (7 : ZMod (7 ^ 5)) * (PadicInt.toZModPow 5 m) ^ n =
      (7 : ZMod (7 ^ 5)) * ((c : ZMod (7 ^ 5)) ^ n) := fun n hn => by
    induction n with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => simpa using h7m
      | succ s =>
        calc (7 : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 m ^ (s + 2)
            = (7 * PadicInt.toZModPow 5 m ^ (s + 1)) * PadicInt.toZModPow 5 m := by ring
          _ = (7 * (c : ZMod (7 ^ 5)) ^ (s + 1)) * PadicInt.toZModPow 5 m := by rw [ih (by omega)]
          _ = (c : ZMod (7 ^ 5)) ^ (s + 1) * (7 * PadicInt.toZModPow 5 m) := by ring
          _ = (c : ZMod (7 ^ 5)) ^ (s + 1) * (7 * (c : ZMod (7 ^ 5))) := by rw [h7m]
          _ = 7 * (c : ZMod (7 ^ 5)) ^ (s + 2) := by ring
  have h8428 : (8428 : ZMod (7 ^ 5)) = 7 * 1204 := by decide
  have h11319 : (11319 : ZMod (7 ^ 5)) = 7 * 1617 := by decide
  have h4802 : (4802 : ZMod (7 ^ 5)) = 7 * 686 := by decide
  unfold h7TinyW5
  congr 1
  · unfold intModSerN4; rw [h8428, h11319, h4802]
    linear_combination (nuWBasis4 k Q).coeff ⟨0, by omega⟩ * h7m + 1204 * (nuWBasis4 k Q).coeff ⟨1, by omega⟩ * hpow 2 (by omega) +
      1617 * (nuWBasis4 k Q).coeff ⟨2, by omega⟩ * hpow 3 (by omega) + 686 * (nuWBasis4 k Q).coeff ⟨3, by omega⟩ * hpow 4 (by omega)
  · refine Finset.sum_congr rfl fun i _ => congrArg _ (by
      unfold intModSer5; rw [h8428, h11319, h4802]
      linear_combination (diskOmega5 Q i).c0 * h7m + 1204 * (diskOmega5 Q i).c1 * hpow 2 (by omega) +
        1617 * (diskOmega5 Q i).c2 * hpow 3 (by omega) + 686 * (diskOmega5 Q i).c3 * hpow 4 (by omega))

private lemma toZModPow5_h7LocQ7_vacant_cubic (cert : VacantCubicCert)
    (G F : Stage2.V 3 ℤ_[7])
    (hF_ne : mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F ≠ 0)
    (hG_ne : mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G ≠ 0)
    (m : Fin 3 → ℤ_[7])
    (hG5 : ∀ i : Fin (reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 G i) = (cert.G5.getD i.1 0 : ZMod (7 ^ 5)))
    (hF5 : ∀ i : Fin (reducedMonList 3).length, PadicInt.toZModPow 5 (finOfVec 3 F i) = (cert.F5.getD i.1 0 : ZMod (7 ^ 5)))
    (hm4 : ∀ r : Fin 3, PadicInt.toZModPow 4 (m r) = (cert.ms r : ZMod (7 ^ 4)))
    (hdiv : divFuncRaw
      (toFuncFieldUnit 3 (mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F) hF_ne /
       toFuncFieldUnit 3 (mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G) hG_ne) =
      (∑ r : Fin 3, Finsupp.single (ptPlace (diskParamPt (cert.pos r) 0)) (1 : ℤ)) -
      (∑ r : Fin 3, Finsupp.single (ptPlace (diskParamPt (cert.neg r) 0)) (1 : ℤ)) +
      tinyDiv [(cert.B3 0, m 0, 0), (cert.B3 1, m 1, 0), (cert.B3 2, m 2, 0)])
    (k : Fin 3)
    (huF0 : mod5To7 (quotMulMat (goldCubicP5 0) (evalVdList_quot 3 (goldCubicP5 0) cert.F5 (goldCubicX5 0) (goldCubicY5 0) quotOne)).det ≠ 0)
    (huG0 : mod5To7 (quotMulMat (goldCubicP5 0) (evalVdList_quot 3 (goldCubicP5 0) cert.G5 (goldCubicX5 0) (goldCubicY5 0) quotOne)).det ≠ 0)
    (huFk : mod5To7 (quotMulMat (goldCubicP5 k.succ) (evalVdList_quot 3 (goldCubicP5 k.succ) cert.F5 (goldCubicX5 k.succ) (goldCubicY5 k.succ) quotOne)).det ≠ 0)
    (huGk : mod5To7 (quotMulMat (goldCubicP5 k.succ) (evalVdList_quot 3 (goldCubicP5 k.succ) cert.G5 (goldCubicX5 k.succ) (goldCubicY5 k.succ) quotOne)).det ≠ 0) :
    (∑ r : Fin 3, PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 (cert.pos r)) (WBasisQ7 k))) -
    (∑ r : Fin 3, PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 (cert.neg r)) (WBasisQ7 k))) +
    (∑ r : Fin 3, h7TinyW5 k (cert.B3 r) (cert.ms r : ZMod (7 ^ 5))) =
      log7RatioW5 3 cert.F5 cert.G5 k := by
  let u := toFuncFieldUnit 3 (mapV 3 (algebraMap ℤ_[7] ℚ_[7]) F) hF_ne /
           toFuncFieldUnit 3 (mapV 3 (algebraMap ℤ_[7] ℚ_[7]) G) hG_ne
  obtain ⟨hdisj_u, hlog_u⟩ := toZModPow5_log7_evalDiv_WBasisQ7 hF5 hG5 k huF0 huG0 huFk huGk hF_ne hG_ne
  let T0 : Div0 ℚ_[7] := ⟨tinyDiv [(cert.B3 0, m 0, 0)], degDiv_tinyDiv _⟩
  let T1 : Div0 ℚ_[7] := ⟨tinyDiv [(cert.B3 1, m 1, 0)], degDiv_tinyDiv _⟩
  let T2 : Div0 ℚ_[7] := ⟨tinyDiv [(cert.B3 2, m 2, 0)], degDiv_tinyDiv _⟩
  have hsum_eq : divFunc u =
      ((baseDiv0Q7 (cert.pos 0) + baseDiv0Q7 (cert.pos 1) + baseDiv0Q7 (cert.pos 2)) -
       (baseDiv0Q7 (cert.neg 0) + baseDiv0Q7 (cert.neg 1) + baseDiv0Q7 (cert.neg 2))) +
      (T0 + T1 + T2) := by
    apply Subtype.ext; change divFuncRaw u = _; rw [hdiv]
    ext v; simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, Fin.sum_univ_three, baseDiv0Q7, T0, T1, T2,
      tinyDiv, add_zero, Finsupp.add_apply, Finsupp.sub_apply]; ring
  have hdB := fun Q => disjoint_baseDiv0Q7_WBasisQ7 Q k
  have hdT := fun r : Fin 3 => disjoint_tinyDiv1_WBasisQ7 (cert.B3 r) (m r) k
  have hda : ∀ {A B : Div0 ℚ_[7]}, Disjoint A.1.support (WBasisQ7 k).1.support →
      Disjoint B.1.support (WBasisQ7 k).1.support → Disjoint (A + B).1.support (WBasisQ7 k).1.support :=
    fun hA hB => Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨hA, hB⟩)
  have hds : ∀ {A B : Div0 ℚ_[7]}, Disjoint A.1.support (WBasisQ7 k).1.support →
      Disjoint B.1.support (WBasisQ7 k).1.support → Disjoint (A - B).1.support (WBasisQ7 k).1.support :=
    fun hA hB => Disjoint.mono_left Finsupp.support_sub (Finset.disjoint_union_left.mpr ⟨hA, hB⟩)
  have hp := congrArg (fun D => PadicInt.toZModPow 5 (h7LocQ7 D (WBasisQ7 k))) hsum_eq
  rw [h7LocQ7_divFunc u (WBasisQ7 k) hdisj_u, hlog_u,
    h7LocQ7_add_left (hds (hda (hda (hdB _) (hdB _)) (hdB _)) (hda (hda (hdB _) (hdB _)) (hdB _)))
      (hda (hda (hdT 0) (hdT 1)) (hdT 2)),
    h7LocQ7_sub_left (hda (hda (hdB _) (hdB _)) (hdB _)) (hda (hda (hdB _) (hdB _)) (hdB _)),
    h7LocQ7_add_left (hda (hdB _) (hdB _)) (hdB _), h7LocQ7_add_left (hdB _) (hdB _),
    h7LocQ7_add_left (hda (hdB _) (hdB _)) (hdB _), h7LocQ7_add_left (hdB _) (hdB _),
    h7LocQ7_add_left (hda (hdT 0) (hdT 1)) (hdT 2), h7LocQ7_add_left (hdT 0) (hdT 1)] at hp
  simp only [map_add, map_sub, toZModPow5_h7LocQ7_tiny_WBasis, T0, T1, T2] at hp
  rw [h7TinyW5_eq_of_mod4 k (cert.B3 0) (m 0) (cert.ms 0) (hm4 0),
    h7TinyW5_eq_of_mod4 k (cert.B3 1) (m 1) (cert.ms 1) (hm4 1),
    h7TinyW5_eq_of_mod4 k (cert.B3 2) (m 2) (cert.ms 2) (hm4 2)] at hp
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; exact hp.symm

/-- **Master Base-Height Theorem for All 11 Disks**:
for EVERY `Q : Disk11` and EVERY `k : Fin 3`,
`PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 Q) (WBasisQ7 k)) = baseHeightW5 Q k`! -/
theorem toZModPow5_h7LocQ7_base_WBasis (Q : Disk11) (k : Fin 3) :
    PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 Q) (WBasisQ7 k)) = baseHeightW5 Q k := by
  have hP0 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P0) (WBasisQ7 k)) = baseHeightW5 .P0 k := by
    have hz : baseDiv0Q7 .P0 = 0 := Subtype.ext (by
      change Finsupp.single (ptPlace (diskParamPt .P0 0)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1 = 0
      rw [← ptPlace_diskParamPt_inf .P0]; exact sub_self _)
    rw [hz, h7LocQ7_zero_left, map_zero]; fin_cases k <;> rfl
  have hP1 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P1) (WBasisQ7 k)) = baseHeightW5 .P1 k := toZModPow5_baseHeightW_P124 0 k
  have hP2 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P2) (WBasisQ7 k)) = baseHeightW5 .P2 k := toZModPow5_baseHeightW_P124 1 k
  have hP4 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P4) (WBasisQ7 k)) = baseHeightW5 .P4 k := toZModPow5_baseHeightW_P124 2 k
  have hP5 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 k)) = baseHeightW5 .P5 k := toZModPow5_baseHeightW_P536 .P5 (Or.inl rfl) k
  have hP3 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P3) (WBasisQ7 k)) = baseHeightW5 .P3 k := toZModPow5_baseHeightW_P536 .P3 (Or.inr (Or.inl rfl)) k
  have hP6 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .P6) (WBasisQ7 k)) = baseHeightW5 .P6 k := toZModPow5_baseHeightW_P536 .P6 (Or.inr (Or.inr rfl)) k
  have hV2 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .V2) (WBasisQ7 k)) = baseHeightW5 .V2 k := by
    obtain ⟨G, F, hF_ne, hG_ne, m, hG5, hF5, hm4, hdiv⟩ := vacant_V2_relation
    have hrel := toZModPow5_h7LocQ7_vacant_cubic certV2 G F hF_ne hG_ne m hG5 hF5 hm4 hdiv k
      (by decide +kernel) (by decide +kernel) (by fin_cases k <;> decide +kernel) (by fin_cases k <;> decide +kernel)
    simp only [Fin.sum_univ_three, hP0, hP1, hP3, hP4, hP5,
      show certV2.pos 0 = .V2 from rfl, show certV2.pos 1 = .P5 from rfl, show certV2.pos 2 = .P0 from rfl,
      show certV2.neg 0 = .P1 from rfl, show certV2.neg 1 = .P3 from rfl, show certV2.neg 2 = .P4 from rfl,
      show certV2.B3 0 = .P2 from rfl, show certV2.B3 1 = .P6 from rfl, show certV2.B3 2 = .V0 from rfl,
      show certV2.ms 0 = 1691 from rfl, show certV2.ms 1 = 1292 from rfl, show certV2.ms 2 = 1370 from rfl] at hrel
    have hsol : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .V2) (WBasisQ7 k)) =
        log7RatioW5 3 certV2.F5 certV2.G5 k - baseHeightW5 .P5 k - baseHeightW5 .P0 k +
        baseHeightW5 .P1 k + baseHeightW5 .P3 k + baseHeightW5 .P4 k -
        h7TinyW5 k .P2 1691 - h7TinyW5 k .P6 1292 - h7TinyW5 k .V0 1370 := by linear_combination hrel
    rw [hsol]; fin_cases k <;> decide +kernel
  have hV0 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .V0) (WBasisQ7 k)) = baseHeightW5 .V0 k := by
    obtain ⟨G, F, hF_ne, hG_ne, m, hG5, hF5, hm4, hdiv⟩ := vacant_V0_relation
    have hrel := toZModPow5_h7LocQ7_vacant_cubic certV0 G F hF_ne hG_ne m hG5 hF5 hm4 hdiv k
      (by decide +kernel) (by decide +kernel) (by fin_cases k <;> decide +kernel) (by fin_cases k <;> decide +kernel)
    simp only [Fin.sum_univ_three, hP0, hP3, hP4, hP6, hV2,
      show certV0.pos 0 = .V0 from rfl, show certV0.pos 1 = .P3 from rfl, show certV0.pos 2 = .P0 from rfl,
      show certV0.neg 0 = .P4 from rfl, show certV0.neg 1 = .P6 from rfl, show certV0.neg 2 = .V2 from rfl,
      show certV0.B3 0 = .P1 from rfl, show certV0.B3 1 = .P5 from rfl, show certV0.B3 2 = .V3 from rfl,
      show certV0.ms 0 = 541 from rfl, show certV0.ms 1 = 1968 from rfl, show certV0.ms 2 = 2391 from rfl] at hrel
    have hsol : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .V0) (WBasisQ7 k)) =
        log7RatioW5 3 certV0.F5 certV0.G5 k - baseHeightW5 .P3 k - baseHeightW5 .P0 k +
        baseHeightW5 .P4 k + baseHeightW5 .P6 k + baseHeightW5 .V2 k -
        h7TinyW5 k .P1 541 - h7TinyW5 k .P5 1968 - h7TinyW5 k .V3 2391 := by linear_combination hrel
    rw [hsol]; fin_cases k <;> decide +kernel
  have hV1 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .V1) (WBasisQ7 k)) = baseHeightW5 .V1 k := by
    have hA_ne : linFormV1 ((0 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7]) ≠ 0 := by
      simpa [Y_V1, linFormV1] using Y_V1_Q7_ne_zero
    have hB_ne : linFormV1 (0 : ℚ_[7]) 0 1 ≠ 0 := by simpa [Z_V1, linFormV1] using Z_V1_Q7_ne_zero
    let u := toFuncFieldUnit 1 (linFormV1 ((0 : ℤ) : ℚ_[7]) ((1 : ℤ) : ℚ_[7]) ((0 : ℤ) : ℚ_[7])) hA_ne /
             toFuncFieldUnit 1 (linFormV1 (0 : ℚ_[7]) 0 1) hB_ne
    have hlog_u := h7LocQ7_linRatio_mod5 0 1 0 [0, 1, 0] k (by decide +kernel)
      (by decide +kernel) (by fin_cases k <;> decide +kernel) hA_ne hB_ne
    dsimp only at hlog_u
    have hsum_eq : divFunc u = baseDiv0Q7 .V1 + baseDiv0Q7 .V0 + baseDiv0Q7 .P3 - baseDiv0Q7 .P1 - baseDiv0Q7 .P2 := by
      apply Subtype.ext
      have hu_eq : u = toFuncFieldUnit 1 (Y_V1 ℚ_[7]) Y_V1_Q7_ne_zero /
          toFuncFieldUnit 1 (Z_V1 ℚ_[7]) Z_V1_Q7_ne_zero := by ext; simp [u, Y_V1, Z_V1, linFormV1]
      change divFuncRaw u = _; rw [hu_eq, vacant_V1_relation]
      ext v; simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, baseDiv0Q7, Finsupp.add_apply, Finsupp.sub_apply]
    have hd := fun D => disjoint_baseDiv0Q7_WBasisQ7 D k
    have hda : ∀ {A B : Div0 ℚ_[7]}, Disjoint A.1.support (WBasisQ7 k).1.support →
        Disjoint B.1.support (WBasisQ7 k).1.support → Disjoint (A + B).1.support (WBasisQ7 k).1.support :=
      fun hA hB => Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨hA, hB⟩)
    have hds : ∀ {A B : Div0 ℚ_[7]}, Disjoint A.1.support (WBasisQ7 k).1.support →
        Disjoint B.1.support (WBasisQ7 k).1.support → Disjoint (A - B).1.support (WBasisQ7 k).1.support :=
      fun hA hB => Disjoint.mono_left Finsupp.support_sub (Finset.disjoint_union_left.mpr ⟨hA, hB⟩)
    change PadicInt.toZModPow 5 (h7LocQ7 (divFunc u) (WBasisQ7 k)) = _ at hlog_u
    rw [hsum_eq, h7LocQ7_sub_left (hds (hda (hda (hd .V1) (hd .V0)) (hd .P3)) (hd .P1)) (hd .P2),
      h7LocQ7_sub_left (hda (hda (hd .V1) (hd .V0)) (hd .P3)) (hd .P1),
      h7LocQ7_add_left (hda (hd .V1) (hd .V0)) (hd .P3), h7LocQ7_add_left (hd .V1) (hd .V0)] at hlog_u
    simp only [map_add, map_sub, hV0, hP3, hP1, hP2] at hlog_u
    have hsol : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .V1) (WBasisQ7 k)) =
        log7RatioW5 1 [0, 1, 0] [0, 0, 1] k - baseHeightW5 .V0 k - baseHeightW5 .P3 k +
        baseHeightW5 .P1 k + baseHeightW5 .P2 k := by linear_combination hlog_u
    rw [hsol]; fin_cases k <;> decide +kernel
  have hV3 : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .V3) (WBasisQ7 k)) = baseHeightW5 .V3 k := by
    obtain ⟨G, F, hF_ne, hG_ne, m, hG5, hF5, hm4, hdiv⟩ := vacant_V3_relation
    have hrel := toZModPow5_h7LocQ7_vacant_cubic certV3 G F hF_ne hG_ne m hG5 hF5 hm4 hdiv k
      (by decide +kernel) (by decide +kernel) (by fin_cases k <;> decide +kernel) (by fin_cases k <;> decide +kernel)
    simp only [Fin.sum_univ_three, hP0, hP1, hP3, hV0, hV1,
      show certV3.pos 0 = .V3 from rfl, show certV3.pos 1 = .P1 from rfl, show certV3.pos 2 = .V1 from rfl,
      show certV3.neg 0 = .P3 from rfl, show certV3.neg 1 = .V0 from rfl, show certV3.neg 2 = .P0 from rfl,
      show certV3.B3 0 = .P2 from rfl, show certV3.B3 1 = .P4 from rfl, show certV3.B3 2 = .P6 from rfl,
      show certV3.ms 0 = 248 from rfl, show certV3.ms 1 = 444 from rfl, show certV3.ms 2 = 424 from rfl] at hrel
    have hsol : PadicInt.toZModPow 5 (h7LocQ7 (baseDiv0Q7 .V3) (WBasisQ7 k)) =
        log7RatioW5 3 certV3.F5 certV3.G5 k - baseHeightW5 .P1 k - baseHeightW5 .V1 k +
        baseHeightW5 .P3 k + baseHeightW5 .V0 k + baseHeightW5 .P0 k -
        h7TinyW5 k .P2 248 - h7TinyW5 k .P4 444 - h7TinyW5 k .P6 424 := by linear_combination hrel
    rw [hsol]; fin_cases k <;> decide +kernel
  cases Q
  · exact hP0
  · exact hP1
  · exact hP2
  · exact hP3
  · exact hP4
  · exact hP5
  · exact hP6
  · exact hV0
  · exact hV1
  · exact hV2
  · exact hV3

end BdmtvSplitCartan13.Stage4

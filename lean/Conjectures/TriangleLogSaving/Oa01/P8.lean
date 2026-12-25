import Conjectures.TriangleLogSaving.Oa01.P1
import Conjectures.TriangleLogSaving.Oa01.P2
import Conjectures.TriangleLogSaving.Oa01.P3
import Conjectures.TriangleLogSaving.Oa01.P6
import Conjectures.TriangleLogSaving.Oa01.P7

open Finset

namespace WOa01

lemma cover4_spec (l0 l1 l2 l3 : List ℤ) (h : cover4 l0 l1 l2 l3 = true)
    (e : ℕ) (he : e < l0.length) :
    vecGet l0 e ≠ 0 ∨ vecGet l1 e ≠ 0 ∨ vecGet l2 e ≠ 0 ∨ vecGet l3 e ≠ 0 := by
  induction e generalizing l0 l1 l2 l3 with
  | zero =>
    cases l0 with
    | nil => cases he
    | cons a as =>
      cases l1 with | nil => simp [cover4] at h | cons b bs =>
      cases l2 with | nil => simp [cover4] at h | cons c cs =>
      cases l3 with | nil => simp [cover4] at h | cons d ds =>
      simp only [cover4, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      simp only [vecGet, List.getD_cons_zero]; tauto
  | succ e ih =>
    cases l0 with
    | nil => cases he
    | cons a as =>
      cases l1 with | nil => simp [cover4] at h | cons b bs =>
      cases l2 with | nil => simp [cover4] at h | cons c cs =>
      cases l3 with | nil => simp [cover4] at h | cons d ds =>
      simp only [cover4, Bool.and_eq_true] at h
      simp only [vecGet, List.getD_cons_succ]
      exact ih as bs cs ds h.2 (Nat.lt_of_succ_lt_succ he)

lemma lin_eval (U : Finset ℕ) (w : ℕ → ℝ) :
    lin U w = ∑ x ∈ D, (atU U x : ℝ) * w x := by
  apply sum_congr rfl; intro x _; by_cases hx : x ∈ U <;> simp [atU, hx]

lemma lin_pair_inv (H U1 V1 U2 V2 : Finset ℕ)
    (h1 : U1 ∪ V1 = H) (hd1 : Disjoint U1 V1)
    (h2 : U2 ∪ V2 = H) (hd2 : Disjoint U2 V2) (w : ℕ → ℝ) :
    lin U1 w + lin V1 w = lin U2 w + lin V2 w := by
  simp only [lin, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have half (U V : Finset ℕ) (hu : U ∪ V = H) (hd : Disjoint U V) :
      (if x ∈ U then -w x else w x) + (if x ∈ V then -w x else w x) =
        if x ∈ H then 0 else w x + w x := by
    by_cases hxH : x ∈ H
    · rw [if_pos hxH]
      have hor : x ∈ U ∨ x ∈ V := mem_union.mp (hu.symm ▸ hxH)
      by_cases hxU : x ∈ U
      · have hxV : x ∉ V := Finset.disjoint_left.mp hd hxU; simp [hxU, hxV]
      · have hxV : x ∈ V := hor.resolve_left hxU; simp [hxU, hxV]
    · rw [if_neg hxH]
      have hxU : x ∉ U := fun h => hxH (hu ▸ mem_union_left V h)
      have hxV : x ∉ V := fun h => hxH (hu ▸ mem_union_right U h)
      simp [hxU, hxV]
  rw [half U1 V1 h1 hd1, half U2 V2 h2 hd2]

lemma sum_Ifix_coeff (v : List ℤ) {x : ℕ} (hx : x ∈ D) :
    (∑ i ∈ Ifix, vecGet v i * atU (r0 i) x) = coeffFix v x := by
  unfold coeffFix
  rw [← indexFix_ok x hx, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_; unfold atU; split <;> ring

lemma pair_sum_val (v : List ℤ) (H U : List ℕ) (hsub : ∀ a ∈ U, a ∈ H) (i j x : ℕ) :
    vecGet v i * atU U.toFinset x + vecGet v j * atU (H.toFinset \ U.toFinset) x =
      pairContrib v H U i j x := by
  unfold pairContrib atU
  by_cases hxU : x ∈ U
  · have hxH : x ∈ H := hsub x hxU
    have hcU : U.contains x = true := List.contains_iff_mem.mpr hxU
    simp only [List.mem_toFinset, mem_sdiff, hxU, hxH, not_true_eq_false, and_false,
      ↓reduceIte, hcU]; ring
  · have hcU : U.contains x = false := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hxU)
    by_cases hxH : x ∈ H
    · have hcH : H.contains x = true := List.contains_iff_mem.mpr hxH
      simp only [List.mem_toFinset, mem_sdiff, hxU, hxH, not_false_eq_true, and_true,
        ↓reduceIte, hcU, hcH, Bool.false_eq_true]; ring
    · have hcH : H.contains x = false := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hxH)
      simp only [List.mem_toFinset, mem_sdiff, hxU, hxH, false_and,
        ↓reduceIte, hcU, hcH, Bool.false_eq_true]; ring

lemma pair_sum_sym (v : List ℤ) (H U : List ℕ) (hsub : ∀ a ∈ U, a ∈ H) (i j x : ℕ)
    (heq : vecGet v i = vecGet v j) :
    vecGet v i * atU U.toFinset x + vecGet v j * atU (H.toFinset \ U.toFinset) x =
      pairContribSym v H i x := by
  rw [pair_sum_val v H U hsub i j x, pairContrib, pairContribSym, ← heq]
  by_cases hxU : x ∈ U
  · have hxH : x ∈ H := hsub x hxU
    have hcU : U.contains x = true := List.contains_iff_mem.mpr hxU
    have hcH : H.contains x = true := List.contains_iff_mem.mpr hxH
    simp only [hcU, hcH, ↓reduceIte]; ring
  · have hcU : U.contains x = false := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hxU)
    by_cases hxH : x ∈ H
    · have hcH : H.contains x = true := List.contains_iff_mem.mpr hxH
      simp only [hcU, hcH, Bool.false_eq_true, ↓reduceIte]; ring
    · have hcH : H.contains x = false := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hxH)
      simp only [hcU, hcH, Bool.false_eq_true, ↓reduceIte]; ring

lemma dual_tab (v : List ℤ) (U1 U2 U3 : List ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ I, (vecGet v i : ℝ) * lin (tab (U1.toFinset, U2.toFinset, U3.toFinset) i) w) =
    ∑ x ∈ D,
      ((coeffFix v x +
        (vecGet v 94 * atU U1.toFinset x + vecGet v 95 * atU (H1 \ U1.toFinset) x) +
        (vecGet v 138 * atU U2.toFinset x + vecGet v 140 * atU (H2 \ U2.toFinset) x) +
        (vecGet v 175 * atU U3.toFinset x + vecGet v 176 * atU (H3 \ U3.toFinset) x) : ℤ) : ℝ) *
      w x := by
  set c := (U1.toFinset, U2.toFinset, U3.toFinset)
  simp_rw [lin_eval, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have hpart : I = Ifix ∪ ({94, 95} ∪ ({138, 140} ∪ {175, 176})) := by decide +kernel
  have hd1 : Disjoint Ifix ({94, 95} ∪ ({138, 140} ∪ {175, 176})) := by decide +kernel
  have hd2 : Disjoint ({94, 95} : Finset ℕ) ({138, 140} ∪ {175, 176}) := by decide +kernel
  have hd3 : Disjoint ({138, 140} : Finset ℕ) {175, 176} := by decide +kernel
  have hsum : (∑ i ∈ I, vecGet v i * atU (tab c i) x) =
      coeffFix v x +
      (vecGet v 94 * atU U1.toFinset x + vecGet v 95 * atU (H1 \ U1.toFinset) x) +
      (vecGet v 138 * atU U2.toFinset x + vecGet v 140 * atU (H2 \ U2.toFinset) x) +
      (vecGet v 175 * atU U3.toFinset x + vecGet v 176 * atU (H3 \ U3.toFinset) x) := by
    rw [hpart, sum_union hd1, sum_union hd2, sum_union hd3]
    have hfix : (∑ i ∈ Ifix, vecGet v i * atU (tab c i) x) = coeffFix v x := by
      rw [← sum_Ifix_coeff v hx]; exact sum_congr rfl fun i hi => by rw [tab_fix c hi]
    rw [hfix, sum_pair (by decide), sum_pair (by decide), sum_pair (by decide)]
    simp [tab, c]; ring
  rw [← hsum, Int.cast_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_; rw [Int.cast_mul, mul_assoc]

lemma dot_zero_of_coeff_zero (v : List ℤ) (U1 U2 U3 : List ℕ) (w : ℕ → ℝ)
    (hcoeff : ∀ x ∈ D,
      coeffFix v x +
      (vecGet v 94 * atU U1.toFinset x + vecGet v 95 * atU (H1 \ U1.toFinset) x) +
      (vecGet v 138 * atU U2.toFinset x + vecGet v 140 * atU (H2 \ U2.toFinset) x) +
      (vecGet v 175 * atU U3.toFinset x + vecGet v 176 * atU (H3 \ U3.toFinset) x) = 0) :
    (∑ i ∈ I, (vecGet v i : ℝ) * lin (tab (U1.toFinset, U2.toFinset, U3.toFinset) i) w) = 0 := by
  rw [dual_tab]
  exact sum_eq_zero fun x hx => by rw [hcoeff x hx, Int.cast_zero, zero_mul]

lemma full_rank_of_all_zero (U1 U2 U3 : List ℕ)
    (h1s : ∀ a ∈ U1, a ∈ H1L) (h2s : ∀ a ∈ U2, a ∈ H2L) (h3s : ∀ a ∈ U3, a ∈ H3L)
    (w : ℕ → ℝ) (hall : ∀ i ∈ I, lin (tab (U1.toFinset, U2.toFinset, U3.toFinset) i) w = 0) :
    ∀ x ∈ D, w x = 0 := by
  have hrestore (j : ℕ) (hj : j ∈ range 3) : lin (r0 (restoredRows.getD j 0)) w = 0 := by
    obtain ⟨hlen, hfac, hsym, hcoef⟩ := restoreOK j hj
    have hdual := dual_tab (restoreMasks.getD j []) U1 U2 U3 w
    rw [sum_eq_zero (fun k hk => by rw [hall k hk, mul_zero])] at hdual
    have hmul : (restoreFactors.getD j 0 : ℝ) * lin (r0 (restoredRows.getD j 0)) w = 0 := by
      rw [lin_eval, mul_sum, hdual]
      refine sum_congr rfl fun x hx => ?_
      have hc : coeffFix (restoreMasks.getD j []) x +
          (vecGet (restoreMasks.getD j []) 94 * atU U1.toFinset x +
            vecGet (restoreMasks.getD j []) 95 * atU (H1 \ U1.toFinset) x) +
          (vecGet (restoreMasks.getD j []) 138 * atU U2.toFinset x +
            vecGet (restoreMasks.getD j []) 140 * atU (H2 \ U2.toFinset) x) +
          (vecGet (restoreMasks.getD j []) 175 * atU U3.toFinset x +
            vecGet (restoreMasks.getD j []) 176 * atU (H3 \ U3.toFinset) x) =
          restoreFactors.getD j 0 * atU (r0 (restoredRows.getD j 0)) x := by
        dsimp only [H1, H2, H3]
        rw [coeffFix_eq_fast _ hlen hx,
          pair_sum_sym _ H1L U1 h1s 94 95 x (hsym.1 rfl),
          pair_sum_sym _ H2L U2 h2s 138 140 x (hsym.2.1 rfl),
          pair_sum_sym _ H3L U3 h3s 175 176 x (hsym.2.2 rfl)]
        have h1 := hcoef x hx; unfold coeffSymF at h1; rw [h1]; congr 1
        unfold atL atU r0 KAO.r row0
        by_cases hxm : x ∈ KAO.rowList (restoredRows.getD j 0)
        · simp [List.contains_iff_mem.mpr hxm, hxm]
        · have hcf : (KAO.rowList (restoredRows.getD j 0)).contains x = false :=
            Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hxm)
          simp [hcf, hxm]
      rw [hc, Int.cast_mul, mul_assoc]
    exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hfac)
  have h94 : lin (r0 94) w = 0 := hrestore 0 (by decide)
  have h138 : lin (r0 138) w = 0 := hrestore 1 (by decide)
  have h175 : lin (r0 175) w = 0 := hrestore 2 (by decide)
  have hsub1 : U1.toFinset ⊆ H1 := fun a ha => List.mem_toFinset.mpr (h1s a (List.mem_toFinset.mp ha))
  have hsub2 : U2.toFinset ⊆ H2 := fun a ha => List.mem_toFinset.mpr (h2s a (List.mem_toFinset.mp ha))
  have hsub3 : U3.toFinset ⊆ H3 := fun a ha => List.mem_toFinset.mpr (h3s a (List.mem_toFinset.mp ha))
  have h95 : lin (r0 95) w = 0 := by
    have heq := lin_pair_inv H1 (r0 94) (r0 95) U1.toFinset (H1 \ U1.toFinset)
      H_eqs.1 old_pairs_disjoint.1 (union_sdiff_of_subset hsub1) disjoint_sdiff_self_right w
    have a94 : lin U1.toFinset w = 0 := by simpa [tab] using hall 94 (by decide)
    have a95 : lin (H1 \ U1.toFinset) w = 0 := by simpa [tab] using hall 95 (by decide)
    linarith
  have h140 : lin (r0 140) w = 0 := by
    have heq := lin_pair_inv H2 (r0 138) (r0 140) U2.toFinset (H2 \ U2.toFinset)
      H_eqs.2.1 old_pairs_disjoint.2.1 (union_sdiff_of_subset hsub2) disjoint_sdiff_self_right w
    have a138 : lin U2.toFinset w = 0 := by simpa [tab] using hall 138 (by decide)
    have a140 : lin (H2 \ U2.toFinset) w = 0 := by simpa [tab] using hall 140 (by decide)
    linarith
  have h176 : lin (r0 176) w = 0 := by
    have heq := lin_pair_inv H3 (r0 175) (r0 176) U3.toFinset (H3 \ U3.toFinset)
      H_eqs.2.2 old_pairs_disjoint.2.2 (union_sdiff_of_subset hsub3) disjoint_sdiff_self_right w
    have a175 : lin U3.toFinset w = 0 := by simpa [tab] using hall 175 (by decide)
    have a176 : lin (H3 \ U3.toFinset) w = 0 := by simpa [tab] using hall 176 (by decide)
    linarith
  apply KAO.linearOK w
  intro i hi
  change lin (r0 i) w = 0
  by_cases hm : i ∈ modRows
  · simp only [modRows, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h94
    · exact h95
    · exact h138
    · exact h140
    · exact h175
    · exact h176
  · have hfix : i ∈ Ifix := mem_sdiff.mpr ⟨hi, hm⟩
    have := hall i hi
    rwa [tab_fix _ hfix] at this

def rankOKProp (c : Finset ℕ × Finset ℕ × Finset ℕ) : Prop :=
  ∀ e ∈ I, ∀ w : ℕ → ℝ,
    (∀ i ∈ I.erase e, lin (tab c i) w = 0) → ∀ x ∈ D, w x = 0

lemma rankOK_of_tq {c : Finset ℕ × Finset ℕ × Finset ℕ}
    (hc : c ∈ S1TQF ×ˢ (S2TQF ×ˢ S3TQF)) : rankOKProp c := by
  rcases c with ⟨c1, c2, c3⟩
  obtain ⟨h1F, h23F⟩ := mem_product.mp hc
  obtain ⟨h2F, h3F⟩ := mem_product.mp h23F
  obtain ⟨U1, hU1, rfl⟩ := mem_toFinsetSet h1F
  obtain ⟨U2, hU2, rfl⟩ := mem_toFinsetSet h2F
  obtain ⟨U3, hU3, rfl⟩ := mem_toFinsetSet h3F
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hU1
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hU2
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hU3
  have ha2 : a ∈ range 2 := mem_range.mpr (tq_lens.1 ▸ ha)
  have hb8 : b ∈ range 8 := mem_range.mpr (tq_lens.2.1 ▸ hb)
  have hk4 : k ∈ range 4 := mem_range.mpr (tq_lens.2.2 ▸ hk)
  have hU1eq : S1TQL[a] = S1TQL.getD a [] := (List.getD_eq_getElem _ _ ha).symm
  have hU2eq : S2TQL[b] = S2TQL.getD b [] := (List.getD_eq_getElem _ _ hb).symm
  have hU3eq : S3TQL[k] = S3TQL.getD k [] := (List.getD_eq_getElem _ _ hk).symm
  rw [hU1eq, hU2eq, hU3eq]
  have h1s := tq_sub_H.1 a ha2
  have h2s := tq_sub_H.2.1 b hb8
  have h3s := tq_sub_H.2.2 k hk4
  intro e he w hw
  apply full_rank_of_all_zero _ _ _ h1s h2s h3s w
  have restore_e (v : List ℤ) (hvne : vecGet v e ≠ 0)
      (hdot : (∑ i ∈ I, (vecGet v i : ℝ) *
        lin (tab ((S1TQL.getD a []).toFinset, (S2TQL.getD b []).toFinset,
          (S3TQL.getD k []).toFinset) i) w) = 0) :
      lin (tab ((S1TQL.getD a []).toFinset, (S2TQL.getD b []).toFinset,
        (S3TQL.getD k []).toFinset) e) w = 0 := by
    rw [sum_eq_single_of_mem e he (fun i hi hne => by rw [hw i (mem_erase.mpr ⟨hne, hi⟩), mul_zero])] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left (by exact_mod_cast hvne)
  have he_zero : lin (tab ((S1TQL.getD a []).toFinset, (S2TQL.getD b []).toFinset,
      (S3TQL.getD k []).toFinset) e) w = 0 := by
    have hcov := cover4_spec _ _ _ _ (cover_all_64.2 a ha2 b hb8 k hk4) e
      (by rw [cover_all_64.1]; exact mem_range.mp he)
    rcases hcov with h0 | h1 | h2 | h3
    · refine restore_e lker0 h0 (dot_zero_of_coeff_zero _ _ _ _ _ fun x hx => ?_)
      dsimp only [H1, H2, H3]
      rw [coeffFix_eq_fast _ lker0_ok.1 hx,
        pair_sum_sym _ H1L _ h1s 94 95 x (lker0_ok.2.1.1 rfl),
        pair_sum_sym _ H2L _ h2s 138 140 x (lker0_ok.2.1.2.1 rfl),
        pair_sum_sym _ H3L _ h3s 175 176 x (lker0_ok.2.1.2.2 rfl)]
      exact lker0_ok.2.2 x hx
    · refine restore_e (v1List.getD a []) h1 (dot_zero_of_coeff_zero _ _ _ _ _ fun x hx => ?_)
      dsimp only [H1, H2, H3]
      rw [coeffFix_eq_fast _ (v1_ok a ha2).1 hx,
        pair_sum_val _ H1L _ h1s 94 95 x,
        pair_sum_sym _ H2L _ h2s 138 140 x ((v1_ok a ha2).2.1.2.1 rfl),
        pair_sum_sym _ H3L _ h3s 175 176 x ((v1_ok a ha2).2.1.2.2 rfl)]
      exact (v1_ok a ha2).2.2 x hx
    · refine restore_e (v2List.getD b []) h2 (dot_zero_of_coeff_zero _ _ _ _ _ fun x hx => ?_)
      dsimp only [H1, H2, H3]
      rw [coeffFix_eq_fast _ (v2_ok b hb8).1 hx,
        pair_sum_sym _ H1L _ h1s 94 95 x ((v2_ok b hb8).2.1.1 rfl),
        pair_sum_val _ H2L _ h2s 138 140 x,
        pair_sum_sym _ H3L _ h3s 175 176 x ((v2_ok b hb8).2.1.2.2 rfl)]
      exact (v2_ok b hb8).2.2 x hx
    · refine restore_e (v3List.getD k []) h3 (dot_zero_of_coeff_zero _ _ _ _ _ fun x hx => ?_)
      dsimp only [H1, H2, H3]
      rw [coeffFix_eq_fast _ (v3_ok k hk4).1 hx,
        pair_sum_sym _ H1L _ h1s 94 95 x ((v3_ok k hk4).2.1.1 rfl),
        pair_sum_sym _ H2L _ h2s 138 140 x ((v3_ok k hk4).2.1.2.1 rfl),
        pair_sum_val _ H3L _ h3s 175 176 x]
      exact (v3_ok k hk4).2.2 x hx
  intro i hi
  by_cases hie : i = e
  · subst hie; exact he_zero
  · exact hw i (mem_erase.mpr ⟨hie, hi⟩)

end WOa01

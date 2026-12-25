import Conjectures.TriangleLogSaving.Oc02.Clique
import Conjectures.TriangleLogSaving.Oc02.Witness

/- SPDX-License-Identifier: Apache-2.0
Positive collisions and the sorted list argument are adapted from
constx1337, OC01 (af48703d9b). For this table the left kernel
rules out every triangle without a common point directly.
-/
namespace OC02Cert
open Finset

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
lemma small : ∀ i ∈ I, (r i).card ≤ 26 := by decide +kernel

lemma exists_outside_union {i j : ℕ} (hi : i < 175) (hj : j < 175) :
    ∃ x ∈ D, x ∉ r i ∧ x ∉ r j := by
  have h : ¬ D ⊆ r i ∪ r j := by
    intro hs
    have hb := (card_le_card hs).trans (card_union_le (r i) (r j))
    have h1 := small i (mem_range.mpr hi)
    have h2 := small j (mem_range.mpr hj)
    rw [D, card_range] at hb
    omega
  obtain ⟨x, hx, hno⟩ := not_subset.mp h
  exact ⟨x, hx, fun h => hno (mem_union_left _ h), fun h => hno (mem_union_right _ h)⟩

lemma row_ne_of_lt {i j : ℕ} (hi : i < 175) (hj : j < 175) (hij : i < j) : r i ≠ r j :=
  fun h => hij.ne (distinct (mem_range.mpr hi) (mem_range.mpr hj) h)

lemma lin_add (U : Finset ℕ) (w v : ℕ → ℝ) :
    lin U (fun x => w x + v x) = lin U w + lin U v := by
  unfold lin; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring

lemma lin_sub (U : Finset ℕ) (w v : ℕ → ℝ) :
    lin U (fun x => w x - v x) = lin U w - lin U v := by
  unfold lin; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring

lemma flip_adj {w v : ℕ → ℝ} (hw : ∀ x ∈ D, 0 < w x) (hv : ∀ x ∈ D, 0 < v x)
    {i j : ℕ} (hi : i < 175) (hj : j < 175) (hij : i < j)
    (hfi : lin (r i) w = -lin (r i) v) (hfj : lin (r j) w = -lin (r j) v) :
    adjB i j = true := by
  let u : ℕ → ℝ := fun x => w x + v x
  have hu : ∀ x ∈ D, 0 < u x := fun x hx => add_pos (hw x hx) (hv x hx)
  have hui : lin (r i) u = 0 := by rw [lin_add]; linarith
  have huj : lin (r j) u = 0 := by rw [lin_add]; linarith
  have hsi : 2 * ∑ x ∈ r i, u x = ∑ x ∈ D, u x := by
    have := lin_eq_sub (inside i (mem_range.mpr hi)) u; linarith
  have hsj : 2 * ∑ x ∈ r j, u x = ∑ x ∈ D, u x := by
    have := lin_eq_sub (inside j (mem_range.mpr hj)) u; linarith
  have hnot_disj : (rb i &&& rb j) ≠ 0 := by
    intro h0
    have hdisj : Disjoint (r i) (r j) := by
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have hb : (rb i &&& rb j).testBit x = true := by
        rw [Nat.testBit_and, (bit i x).mpr hxi, (bit j x).mpr hxj]; rfl
      rw [h0] at hb; simp at hb
    obtain ⟨z, hzD, hzi, hzj⟩ := exists_outside_union hi hj
    have hsub : insert z (r i ∪ r j) ⊆ D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | h1 | h2
      · exact hzD
      · exact inside i (mem_range.mpr hi) h1
      · exact inside j (mem_range.mpr hj) h2
    have hsum_le : ∑ x ∈ insert z (r i ∪ r j), u x ≤ ∑ x ∈ D, u x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => le_of_lt (hu x hx)
    have hz_not : z ∉ r i ∪ r j := by simp [hzi, hzj]
    rw [Finset.sum_insert hz_not, Finset.sum_union hdisj] at hsum_le
    linarith [hu z hzD]
  have hnot_sub_ij : (rb i &&& rb j) ≠ rb i := by
    intro hsub_bit
    have hsub : r i ⊆ r j := by
      intro x hxi
      have hb : (rb i &&& rb j).testBit x = true := by
        rw [hsub_bit]; exact (bit i x).mpr hxi
      rw [Nat.testBit_and, Bool.and_eq_true] at hb
      exact (bit j x).mp hb.2
    have hssub : r i ⊂ r j := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, row_ne_of_lt hi hj hij⟩
    obtain ⟨z, hzj, hzi⟩ := Finset.exists_of_ssubset hssub
    have hle : ∑ x ∈ insert z (r i), u x ≤ ∑ x ∈ r j, u x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hzj, hsub⟩)
        fun x hx _ => le_of_lt (hu x (inside j (mem_range.mpr hj) hx))
    rw [Finset.sum_insert hzi] at hle
    linarith [hu z (inside j (mem_range.mpr hj) hzj)]
  have hnot_sub_ji : (rb i &&& rb j) ≠ rb j := by
    intro hsub_bit
    have hsub : r j ⊆ r i := by
      intro x hxj
      have hb : (rb i &&& rb j).testBit x = true := by
        rw [hsub_bit]; exact (bit j x).mpr hxj
      rw [Nat.testBit_and, Bool.and_eq_true] at hb
      exact (bit i x).mp hb.1
    have hssub : r j ⊂ r i :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, (row_ne_of_lt hi hj hij).symm⟩
    obtain ⟨z, hzi, hzj⟩ := Finset.exists_of_ssubset hssub
    have hle : ∑ x ∈ insert z (r j), u x ≤ ∑ x ∈ r i, u x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hzi, hsub⟩)
        fun x hx _ => le_of_lt (hu x (inside i (mem_range.mpr hi) hx))
    rw [Finset.sum_insert hzj] at hle
    linarith [hu z (inside i (mem_range.mpr hi) hzi)]
  unfold adjB
  simp [hnot_disj, hnot_sub_ij, hnot_sub_ji]


lemma K_annihilate (d : ℕ → ℝ) {l : ℕ} (hl : l < 4) :
    ∑ i ∈ I, (Kval l i : ℝ) * lin (r i) d = 0 := by
  have e (i : ℕ) : lin (r i) d = score d i := lin_score d i
  simp_rw [e]
  interval_cases l
  · exact annihilate d 0
  · exact annihilate d 1
  · exact annihilate d 2
  · exact annihilate d 3

lemma shared_of_mask {i j k : ℕ} (hi : i < 175) (h : (rb i &&& rb j &&& rb k) ≠ 0) :
    ∃ x ∈ D, x ∈ r i ∧ x ∈ r j ∧ x ∈ r k := by
  by_contra hn
  apply h
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and, Bool.and_eq_true, bit, Nat.zero_testBit, Bool.false_eq_true]
  exact ⟨fun hx => hn ⟨x, inside i (mem_range.mpr hi) hx.1.1, hx.1.1, hx.1.2, hx.2⟩,
    False.elim⟩

set_option maxHeartbeats 4000000 in
lemma classify {w v : ℕ → ℝ} (hw : ∀ x ∈ D, 0 < w x) (hv : ∀ x ∈ D, 0 < v x)
    (hagree : ∀ i ∈ I, (lin (r i) w) ^ 2 = (lin (r i) v) ^ 2)
    (hne : ¬ ∀ x ∈ D, w x = v x) :
    let S := I.filter fun i => lin (r i) w ≠ lin (r i) v
    S.card = 3 ∧ ∃ x ∈ D, ∀ i ∈ S, x ∈ r i := by
  let d : ℕ → ℝ := fun x => w x - v x
  let y : ℕ → ℝ := fun i => lin (r i) d
  let F : Finset ℕ := I.filter fun i => lin (r i) w ≠ lin (r i) v
  have hF_sub : ∀ i ∈ F, i < 175 := fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hF_y : ∀ i ∈ F, y i ≠ 0 := by
    intro i hi hy0
    have hne_i := (Finset.mem_filter.mp hi).2
    apply hne_i
    change lin (r i) (fun x => w x - v x) = 0 at hy0
    rw [lin_sub] at hy0; linarith
  have hF_flip : ∀ i ∈ F, lin (r i) w = -lin (r i) v := by
    intro i hi
    have hmem := Finset.mem_filter.mp hi
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hagree i hmem.1) with heq | hneg
    · exact absurd heq hmem.2
    · exact hneg
  have hF_adj : ∀ i ∈ F, ∀ j ∈ F, i < j → adjB i j = true := fun i hi j hj hij =>
    flip_adj hw hv (hF_sub i hi) (hF_sub j hj) hij (hF_flip i hi) (hF_flip j hj)
  have hsumF : ∀ l < 4, ∑ i ∈ F, (Kval l i : ℝ) * y i = 0 := by
    intro l hl
    rw [← K_annihilate d hl]
    refine Finset.sum_subset (Finset.filter_subset _ I) fun i hiI hiF => ?_
    have heq : lin (r i) w = lin (r i) v := by
      by_contra hne_i; exact hiF (Finset.mem_filter.mpr ⟨hiI, hne_i⟩)
    change (Kval l i : ℝ) * lin (r i) (fun x => w x - v x) = 0
    rw [lin_sub, heq, sub_self, mul_zero]
  let L := F.sort (· ≤ ·)
  have hnodup : L.Nodup := F.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := F.pairwise_sort (· ≤ ·)
  have hlt : L.Pairwise (· < ·) := by
    have aux : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
      intro l hs hn
      induction l with
      | nil => exact List.Pairwise.nil
      | cons a t ih =>
        rw [List.pairwise_cons] at hs ⊢
        rw [List.nodup_cons] at hn
        refine ⟨fun b hb => lt_of_le_of_ne (hs.1 b hb) ?_, ih hs.2 hn.2⟩
        intro hab; subst hab; exact hn.1 hb
    exact aux L hsorted hnodup
  have hmemL : ∀ x, x ∈ L ↔ x ∈ F := fun x => F.mem_sort (· ≤ ·)
  have hsumL : ∀ l < 4, (L.map fun i => (Kval l i : ℝ) * y i).sum = 0 := by
    intro l hl
    have hset : L.toFinset = F := by ext x; simp [hmemL]
    rw [← hsumF l hl, ← hset, List.sum_toFinset _ hnodup]
  cases hL : L with
  | nil =>
    exfalso; apply hne
    have hzero : ∀ i ∈ I, lin (r i) d = 0 := by
      intro i hi
      by_contra hne_i
      have hne_wv : lin (r i) w ≠ lin (r i) v := by
        intro heq; apply hne_i; change lin (r i) (fun x => w x - v x) = 0
        rw [lin_sub, heq, sub_self]
      have hm : i ∈ F := Finset.mem_filter.mpr ⟨hi, hne_wv⟩
      have := (hmemL i).mpr hm
      rw [hL] at this; simp at this
    intro x hx; exact sub_eq_zero.mp (from_zero d (fun i hi => (lin_score d i).symm.trans (hzero i hi)) x hx)
  | cons i t1 =>
    have hiF : i ∈ F := (hmemL i).mp (by rw [hL]; simp)
    have hi : i < 175 := hF_sub i hiF
    have hyi : y i ≠ 0 := hF_y i hiF
    cases t1 with
    | nil =>
      obtain ⟨r0, hr0, hdet⟩ := clique_indep1 hi
      have hs := hsumL r0 hr0
      rw [hL] at hs; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
      exact False.elim (hyi (lin_indep1 hdet hs))
    | cons j t2 =>
      have hjF : j ∈ F := (hmemL j).mp (by rw [hL]; simp)
      have hj : j < 175 := hF_sub j hjF
      rw [hL] at hlt
      have hij : i < j := (List.pairwise_cons.mp hlt).1 j (by simp)
      have haij : adjB i j = true := hF_adj i hiF j hjF hij
      cases t2 with
      | nil =>
        obtain ⟨r0, r1, hr0, hr1, hdet⟩ := clique_indep2 hi hj hij haij
        have hs0 := hsumL r0 hr0; have hs1 := hsumL r1 hr1
        rw [hL] at hs0 hs1
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs0 hs1
        exact False.elim (hyi (lin_indep2 hdet hs0 hs1))
      | cons k t3 =>
        have hkF : k ∈ F := (hmemL k).mp (by rw [hL]; simp)
        have hk : k < 175 := hF_sub k hkF
        have hlt2 := (List.pairwise_cons.mp hlt).2
        have hik : i < k := (List.pairwise_cons.mp hlt).1 k (by simp)
        have hjk : j < k := (List.pairwise_cons.mp hlt2).1 k (by simp)
        have haik := hF_adj i hiF k hkF hik
        have hajk := hF_adj j hjF k hkF hjk
        cases t3 with
        | nil =>
          rcases clique_check3 hi hj hk hij hjk haij haik hajk with ⟨r0, r1, r2, hr0, hr1, hr2, hdet⟩ | hdep
          · have hs0 := hsumL r0 hr0; have hs1 := hsumL r1 hr1; have hs2 := hsumL r2 hr2
            rw [hL] at hs0 hs1 hs2
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc] at hs0 hs1 hs2
            exact False.elim (hyi (lin_indep3 hdet hs0 hs1 hs2))
          · obtain ⟨x,hx,xi,xj,xk⟩ := shared_of_mask hi hdep
            have hFeq : F = {i,j,k} := by
              ext u
              rw [← hmemL, hL]
              simp
            change F.card = 3 ∧ ∃ x ∈ D, ∀ u ∈ F, x ∈ r u
            rw [hFeq]
            exact ⟨by simp [hij.ne,hik.ne,hjk.ne], x, hx, by simp [xi,xj,xk]⟩
        | cons l _ =>
          have hlF : l ∈ F := (hmemL l).mp (by rw [hL]; simp)
          have hl : l < 175 := hF_sub l hlF
          have hlt3 := (List.pairwise_cons.mp hlt2).2
          have hil : i < l := (List.pairwise_cons.mp hlt).1 l (by simp)
          have hjl : j < l := (List.pairwise_cons.mp hlt2).1 l (by simp)
          have hkl : k < l := (List.pairwise_cons.mp hlt3).1 l (by simp)
          exact False.elim (no_clique4 hi hj hk hl hij hjk hkl
            haij haik (hF_adj i hiF l hlF hil) hajk (hF_adj j hjF l hlF hjl) (hF_adj k hkF l hlF hkl))

end OC02Cert

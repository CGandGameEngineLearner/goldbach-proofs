import Conjectures.TriangleLogSaving.Ot01.Distinct
import Conjectures.TriangleLogSaving.Ot01.Plan

namespace OT01.Cert
open Finset
open scoped Classical

/- The two kinds of labels designate disjoint sets of rows. The first
   kind retains the old numbering and the second starts at 175. -/
private lemma classify {t : ℕ} {i : ℕ} (hi : i ∈ heavy t) :
    (i ∈ I \ L ∧ r' i = r i) ∨
      ∃ j ∈ ix t, i = 175+j ∧ r' i = cand j := by
  rcases mem_union.mp hi with h|h
  · exact .inl ⟨h,ite_eq_left (show i < 175 from mem_range.mp (mem_sdiff.mp h).1)⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact .inr ⟨j,(mem_inter.mp hj).1,rfl,by simp [r']⟩

private lemma new_row {t : ℕ} {j : ℕ} (hj : j ∈ ix t) : cand j ∈ H t :=
  mem_image.mpr ⟨j,hj,rfl⟩

private lemma labeled {t : ℕ} {i : ℕ} (hi : i ∈ heavy t) : r' i ∈ B ∪ H t := by
  rcases classify hi with ⟨hm,he⟩|⟨j,hj,_,he⟩
  · exact mem_union_left _ (mem_image.mpr ⟨i,hm,he.symm⟩)
  · rw [he]
    exact mem_union_right _ (new_row hj)

private lemma label_inj {t : ℕ} (hn : t ∈ budgets) : Set.InjOn r' ↑(heavy t) := by
  intro i hi j hj e
  have diff {a b : ℕ} (ha : a ∈ I \ L) (hb : b ∈ ix t) : r a ≠ cand b := by
    intro he
    exact (basicH hn (cand b) (new_row hb)).2.1 (mem_image.mpr ⟨a,ha,he⟩)
  rcases classify (t := t) hi with ⟨ha,ea⟩|⟨a,ha,ia,ea⟩ <;>
    rcases classify (t := t) hj with ⟨hb,eb⟩|⟨b,hb,jb,eb⟩ <;>
    rw [ea,eb] at e
  · exact row_inj ha hb e
  · exact (diff ha hb e).elim
  · exact (diff hb ha e.symm).elim
  · rw [ia,jb,hinj hn ha hb e]

private lemma contribute {t : ℕ} {x y z u : ℕ} {s : Trial}
    (hn : t ∈ budgets) (h : 2 ≤ ((heavy t).filter (edge x y z u)).card)
    (e : ∀ i, edge x y z u i → hit (r' i) s) : 2 ≤ count (B ∪ H t) s := by
  let J := (heavy t).filter (edge x y z u)
  have inj : Set.InjOn r' ↑J :=
    fun _ hi _ hj => label_inj hn (mem_filter.mp hi).1 (mem_filter.mp hj).1
  have sub : J.image r' ⊆ (B ∪ H t).filter (fun C => hit C s) := by
    intro C hC
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
    obtain ⟨him,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨labeled him,e i he⟩
  have hc := card_le_card sub
  rw [card_image_of_injOn inj] at hc
  exact h.trans hc

private lemma pair_disjoint {x y z u : ℕ} (hc : ({x,y,z,u} : Finset ℕ).card = 4) :
    Disjoint ({x,y} : Finset ℕ) {z,u} := by
  have four : (({x,y} : Finset ℕ) ∪ {z,u}).card = 4 := by
    simpa only [insert_union,singleton_union] using hc
  have a : ({x,y} : Finset ℕ).card ≤ 2 := by simpa using card_insert_le x ({y} : Finset ℕ)
  have b : ({z,u} : Finset ℕ).card ≤ 2 := by simpa using card_insert_le z ({u} : Finset ℕ)
  have c := card_union_add_card_inter ({x,y} : Finset ℕ) {z,u}
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

set_option maxRecDepth 8192 in
private lemma four_enough (h : Covers) {t : ℕ} (hn : t ∈ budgets) {x y z u : ℕ}
    (ht : (x,y,z,u) ∈ tests) (hne : x ≠ z) : 2 ≤ count (B ∪ H t) (x,y,z,u) := by
  simp only [tests,mem_filter,mem_product] at ht
  obtain ⟨⟨hx,hy,hz,hu⟩,hr⟩ := ht
  obtain ⟨hxy,hzu,hc⟩ := hr.resolve_left (fun h => hne h.1)
  have hd := pair_disjoint hc
  have he : ({x,y} : Finset ℕ) ≠ {z,u} := by
    intro eq
    exact disjoint_left.mp hd (show x ∈ ({x,y} : Finset ℕ) by simp)
      (show x ∈ ({z,u} : Finset ℕ) by rw [← eq];simp)
  apply contribute hn (h t hn x hx y hy hxy z hz u hu he)
  intro i hi
  simpa only [hit,edge,ite_eq_right hne] using hi

/- Rewrite (x,y,x,u) as separating x from y and not separating y from u.
   The first pair is oriented increasingly to fit the coverage certificate. -/
set_option maxRecDepth 8192 in
private lemma three_enough (h : Covers) {t : ℕ} (hn : t ∈ budgets) : three (B ∪ H t) := by
  rintro ⟨x,y,z,u⟩ ht he
  change x = z at he
  subst z
  simp only [tests,mem_filter,mem_product] at ht
  obtain ⟨⟨hx,hy,_,hu⟩,hr⟩ := ht
  rcases hr with ⟨_,hyu,hxy,hxu⟩|⟨_,_,hc⟩
  · rcases lt_or_gt_of_ne hxy with hl|hl
    · have hdiff : ({x,y} : Finset ℕ) ≠ {y,u} := by
        intro eq
        have a : x ∈ ({y,u} : Finset ℕ) := eq ▸ (show x ∈ ({x,y} : Finset ℕ) by simp)
        simp [hxy,hxu] at a
      apply contribute hn (h t hn x hx y hy hl y hy u hu hdiff)
      intro i hi
      simp only [edge,hit,ite_true] at hi ⊢
      tauto
    · have hdiff : ({y,x} : Finset ℕ) ≠ {y,u} := by
        intro eq
        have a : x ∈ ({y,u} : Finset ℕ) := eq ▸ (show x ∈ ({y,x} : Finset ℕ) by simp)
        simp [hxy,hxu] at a
      apply contribute hn (h t hn y hy x hx hl y hy u hu hdiff)
      intro i hi
      simp only [edge,hit,ite_true] at hi ⊢
      tauto
  · exact (disjoint_left.mp (pair_disjoint hc) (show x ∈ ({x,y} : Finset ℕ) by simp)
      (by simp)).elim

set_option maxRecDepth 8192 in
theorem separate_of (h : Covers) {n : ℕ} (hn : n ∈ budgets) : sep (B ∪ H n) := by
  refine ⟨three_enough h hn,?_⟩
  rintro ⟨x,y,z,u⟩ ht hne
  exact four_enough h hn ht hne

end OT01.Cert

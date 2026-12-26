import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.ChooseW

/-! Counting common targets by the two extreme endpoints of a reflection. -/

namespace SevenOdd

open Finset

variable {S L : ZS} {w x y : ℤ}

/-- Entries with a distinct partner summing to w. -/
def matched (S : ZS) (w : ℤ) : ZS :=
  S.filter (fun x => w-x ∈ S ∧ w-x ≠ x)

theorem mem_matched : x ∈ matched S w ↔ x ∈ S ∧ w-x ∈ S ∧ w-x ≠ x :=
  mem_filter

theorem matched_reflect (hx : x ∈ matched S w) : w-x ∈ matched S w := by
  obtain ⟨ha,hb,hne⟩ := mem_matched.mp hx
  exact mem_matched.mpr ⟨hb, by simpa only [sub_sub_cancel] using ha, by omega⟩

/-- Each reflected pair contributes one magnitude. Every entry without
a distinct partner contributes one more, even if its magnitude is zero. -/
theorem few_unmatched {S : ZS} {w : ℤ} :
    S.card + (S \ matched S w).card = 2 * (magnitudes S w).card := by
  let A := (matched S w).filter fun x => x < w-x
  let B := (matched S w).filter fun x => ¬x < w-x
  have hm : matched S w ⊆ S := filter_subset _ _
  have hB : B ⊆ S := (filter_subset _ _).trans hm
  have hpart : A.card + B.card = (matched S w).card := card_filter_add_card_filter_not _
  have hpair : A.card = B.card := by
    refine card_bij' (fun x _ => w-x) (fun y _ => w-y) ?_ ?_ (by intros; omega) (by intros; omega)
    · intro x hx
      obtain ⟨ha,lt⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨matched_reflect ha, by omega⟩
    · intro y hy
      obtain ⟨hb,nlt⟩ := mem_filter.mp hy
      have ne := (mem_matched.mp hb).2.2
      exact mem_filter.mpr ⟨matched_reflect hb, by omega⟩
  have upper {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S) (lt : x < y) (hs : x+y = w) :
      y ∈ B := by
    have he : w-y = x := by omega
    exact mem_filter.mpr ⟨mem_matched.mpr ⟨hy, he.symm ▸ hx, by omega⟩, by omega⟩
  have hrep : (S \ B).card = (magnitudes S w).card := by
    refine card_bij (fun x _ => |2*x-w|) ?_ ?_ ?_
    · exact fun x hx => mem_image_of_mem _ (mem_sdiff.mp hx).1
    · intro x hx y hy he
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      rcases abs_eq_abs.mp he with h | h
      · omega
      rcases lt_trichotomy x y with lt | eq | gt
      · exact (hy' (upper hx hy lt (by omega))).elim
      · exact eq
      · exact (hx' (upper hy hx gt (by omega))).elim
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      by_cases hx' : x ∈ B
      · obtain ⟨hb,nlt⟩ := mem_filter.mp hx'
        obtain ⟨_,hr,ne⟩ := mem_matched.mp hb
        refine ⟨w-x, mem_sdiff.mpr ⟨hr, ?_⟩, abs_eq_abs.mpr (Or.inr (by omega))⟩
        intro h
        have := (mem_filter.mp h).2
        omega
      · exact ⟨x, mem_sdiff.mpr ⟨hx,hx'⟩, rfl⟩
  have := card_sdiff_add_card_eq_card hB
  have := card_sdiff_add_card_eq_card hm
  omega


namespace Endpoints

/-- Rank in either the usual or the reversed ordering. -/
private def rank (S : ZS) (f : ℤ → ℤ) (x : ℤ) : ℕ :=
  (S.filter fun z => f z < f x).card

private lemma rank_lt {f : ℤ → ℤ} (hx : x ∈ S) (h : f x < f y) :
    rank S f x < rank S f y := by
  refine card_lt_card ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz'.trans h⟩
  · intro hsub
    exact (lt_irrefl _) (mem_filter.mp (hsub (mem_filter.mpr ⟨hx,h⟩))).2

private lemma rank_eq {f : ℤ → ℤ} (hx : x ∈ S) (hy : y ∈ S)
    (h : rank S f x = rank S f y) : f x = f y := by
  rcases lt_trichotomy (f x) (f y) with lt | eq | gt
  · exact ((rank_lt hx lt).ne h).elim
  · exact eq
  · exact ((rank_lt hy gt).ne h.symm).elim

/-- Reflect the least matched entry to obtain the greatest. The two
outside intervals are disjoint and contain only unmatched entries. -/
private lemma extremes {e : ℕ} (he : e < S.card) (hw : (S \ matched S w).card ≤ e) :
    ∃ a ∈ S, ∃ b ∈ S, a+b = w ∧ rank S id a + rank S Neg.neg b ≤ e := by
  have hn : (matched S w).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, sdiff_empty] at hw
    exact he.not_ge hw
  let a := (matched S w).min' hn
  let b := w-a
  have ha : a ∈ matched S w := min'_mem _ hn
  have hb : b ∈ matched S w := matched_reflect ha
  have low (x : ℤ) (hx : x ∈ matched S w) : a ≤ x := min'_le _ _ hx
  have high (x : ℤ) (hx : x ∈ matched S w) : x ≤ b := by
    have := low _ (matched_reflect hx)
    unfold b
    omega
  refine ⟨a, (mem_matched.mp ha).1, b, (mem_matched.mp hb).1, by unfold b; omega, ?_⟩
  let U := S.filter fun z => z < a
  let V := S.filter fun z => -z < -b
  have hd : Disjoint U V := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    have := low b hb
    omega
  have hsub : U ∪ V ⊆ S \ matched S w := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hx,hlt⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hx, fun hm => hlt.not_ge (low _ hm)⟩
    · obtain ⟨hx,hlt⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hx, fun hm => (neg_lt_neg_iff.mp hlt).not_ge (high _ hm)⟩
  have hcard := (card_le_card hsub).trans hw
  rw [card_union_of_disjoint hd] at hcard
  exact hcard

/-- Different sums yield different pairs of ranks of their matched extremes. -/
private theorem count {e : ℕ} (he : e < S.card)
    (h : ∀ w ∈ L, (S \ matched S w).card ≤ e) :
    L.card ≤ (((Finset.range (e+1)).product (Finset.range (e+1))).filter
      (fun ij => ij.1 + ij.2 ≤ e)).card := by
  choose! a ha b hb hs hr using fun w hw => extremes he (h w hw)
  refine card_le_card_of_injOn (fun w => (rank S id (a w), rank S Neg.neg (b w))) ?_ ?_
  · intro w hw
    have := hr w hw
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans this)),
       mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans this))⟩, this⟩
  · intro w hw v hv hpair
    have ha' : a w = a v := rank_eq (f := id) (ha w hw) (ha v hv) (congrArg Prod.fst hpair)
    have hb' : -b w = -b v := rank_eq (f := Neg.neg) (hb w hw) (hb v hv) (congrArg Prod.snd hpair)
    have := hs w hw
    have := hs v hv
    omega

end Endpoints

theorem endpoint_count {S L : ZS} {e : ℕ} (he : e < S.card)
    (h : ∀ w ∈ L, (S \ matched S w).card ≤ e) :
    L.card ≤ (((Finset.range (e+1)).product (Finset.range (e+1))).filter
      (fun ij => ij.1 + ij.2 ≤ e)).card :=
  Endpoints.count he h

/-- A common target on all balanced-free fives permits at most eight
magnitudes, hence at most three unmatched entries once S has size 13. -/
theorem commonW {S L : ZS} (hp : 13 ≤ S.card) (hn : L.Nonempty)
    (h : Common 5 W S L) :
    S.card ≤ 16 ∧ L.card ≤ 10 := by
  have small (w : ℤ) (hw : w ∈ L) : S.card + (S \ matched S w).card ≤ 16 := by
    rw [few_unmatched]
    by_contra! big
    obtain ⟨P,hP,hc,hb,havoid⟩ := avoidW (S := S) (w := w) (by omega)
    exact havoid (h P hP hc hb hw)
  obtain ⟨w,hw⟩ := hn
  refine ⟨(Nat.le_add_right _ _).trans (small w hw), ?_⟩
  have he : ∀ v ∈ L, (S \ matched S v).card ≤ 3 := by
    intro v hv
    have := small v hv
    omega
  exact (endpoint_count (by omega) he).trans (by decide)

end SevenOdd

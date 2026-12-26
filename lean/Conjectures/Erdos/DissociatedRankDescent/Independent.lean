import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.DissocLift

open Finset RankDescentLift

namespace RankDescent

variable {E F : Type} [AddCommGroup E] [AddCommGroup F]

/-- Maximum cardinality of a subset with distinct subset sums. -/
noncomputable def dim (A : Finset E) : ℕ := by
  classical
  exact (A.powerset.filter Independent).sup Finset.card

theorem dim_witness (A : Finset E) :
    ∃ B ⊆ A, Independent B ∧ B.card = dim A := by
  classical
  have hemp : Independent (∅ : Finset E) := by
    intro U hU V hV _
    simp_all
  have hn : (A.powerset.filter Independent).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), hemp⟩⟩
  obtain ⟨B, hb, hcard⟩ := exists_mem_eq_sup _ hn Finset.card
  obtain ⟨hB, hi⟩ := mem_filter.mp hb
  exact ⟨B, mem_powerset.mp hB, hi, hcard.symm⟩

theorem le_dim {A B : Finset E} (h : B ⊆ A) (hb : Independent B) :
    B.card ≤ dim A := by
  classical
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr h, hb⟩)

theorem dim_pos (A : Finset E) (h : ∃ i ∈ A, i ≠ 0) : 0 < dim A := by
  obtain ⟨i, hi, hi0⟩ := h
  have hs : Independent ({i} : Finset E) := by
    intro U hU V hV heq
    rcases subset_singleton_iff.mp hU with rfl | rfl <;>
      rcases subset_singleton_iff.mp hV with rfl | rfl <;>
        simp_all
  exact (card_pos.mpr (singleton_nonempty i)).trans_le
    (le_dim (singleton_subset_iff.mpr hi) hs)

private theorem independent_nonzero {B : Finset E} (hB : Independent B) : 0 ∉ B := by
  intro hz
  have h := hB {0} (singleton_subset_iff.mpr hz) ∅ (empty_subset _) (by simp)
  simp at h

/-- Choose a single lift in the original set for each prescribed value. -/
private theorem select_lifts [DecidableEq F] (A : Finset E) (f : E →+ F)
    (Y : Finset F) (hY : Y ⊆ A.image f) :
    ∃ C ⊆ A, Set.InjOn f ↑C ∧ C.image f = Y := by
  classical
  have hex (y : F) (hy : y ∈ Y) : ∃ x ∈ A, f x = y := mem_image.mp (hY hy)
  choose! g hg hfg using hex
  refine ⟨Y.image g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact hg y hy
  · intro x hx x' hx' heq
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx'
    rw [hfg y hy, hfg z hz] at heq
    exact congrArg g heq
  · rw [image_image]
    exact (image_congr hfg).trans image_id

/-- Independent columns in the kernel may be joined to injective lifts
of an independent set in the image. -/
private theorem independent_union [DecidableEq E] [DecidableEq F]
    (X C : Finset E) (f : E →+ F) (hX : Independent X)
    (hzero : ∀ i ∈ X, f i = 0) (hi : Set.InjOn f ↑C)
    (hC : Independent (C.image f)) (hd : Disjoint X C) :
    Independent (X ∪ C) := by
  have partition (U : Finset E) (hU : U ⊆ X ∪ C) : (U ∩ X) ∪ (U ∩ C) = U := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hU]
  have split (U : Finset E) (hU : U ⊆ X ∪ C) :
      U.sum id = (U ∩ X).sum id + (U ∩ C).sum id := by
    have hdis : Disjoint (U ∩ X) (U ∩ C) := hd.mono (inter_subset_right) (inter_subset_right)
    exact (congrArg (fun W : Finset E => W.sum id) (partition U hU).symm).trans
      (sum_union hdis)
  have project (U : Finset E) (hU : U ⊆ X ∪ C) :
      ((U ∩ C).image f).sum id = f (U.sum id) := by
    rw [split U hU, map_add, map_sum, map_sum]
    simp only [id_eq]
    rw [sum_eq_zero (s := U ∩ X) (fun i hi => hzero i (mem_inter.mp hi).2), zero_add]
    exact sum_image (hi.mono (coe_subset.mpr inter_subset_right))
  intro U hU V hV heq
  have hright : U ∩ C = V ∩ C := by
    apply (image_eq_image_iff_of_injOn hi inter_subset_right inter_subset_right).mp
    apply hC _ (image_mono f inter_subset_right) _ (image_mono f inter_subset_right)
    rw [project U hU, project V hV, heq]
  rw [split U hU, split V hV, hright] at heq
  have hleft := hX _ inter_subset_right _ inter_subset_right (add_right_cancel heq)
  exact (partition U hU).symm.trans (by rw [hright, hleft, partition V hV])

theorem dim_quotient [DecidableEq F] (A B : Finset E) (f : E →+ F)
    (h : B ⊆ A) (hz : ∀ i ∈ B, f i = 0) : dim B + dim (A.image f) ≤ dim A := by
  classical
  obtain ⟨X, hX, hx, hcx⟩ := dim_witness B
  obtain ⟨Y, hY, hy, hcy⟩ := dim_witness (A.image f)
  obtain ⟨C, hC, hi, rfl⟩ := select_lifts A f Y hY
  have hzX (i : E) (h : i ∈ X) : f i = 0 := hz i (hX h)
  have hd : Disjoint X C := by
    refine disjoint_left.mpr fun i hix hic => independent_nonzero hy ?_
    exact mem_image.mpr ⟨i, hic, hzX i hix⟩
  have hsum := independent_union X C f hx hzX hi hy hd
  have hn := le_dim (union_subset (hX.trans h) hC) hsum
  rw [card_image_of_injOn hi] at hcy
  rwa [card_union_of_disjoint hd, hcx, hcy] at hn

private theorem subset_insert_cases {E : Type} [DecidableEq E] {x : E} {U B : Finset E}
    (h : U ⊆ insert x B) : U ⊆ B ∨ ∃ V ⊆ B, insert x V = U := by
  simpa only [powerset_insert, mem_union, mem_image, mem_powerset] using mem_powerset.mpr h

/-- A maximum independent subset represents every original point as
a difference of two subset sums. -/
private theorem represent {A B : Finset E} (hB : B ⊆ A) (hb : Independent B)
    (hc : B.card = dim A) (x : E) (hx : x ∈ A) :
    ∃ U ⊆ B, ∃ V ⊆ B, U.sum id - V.sum id = x := by
  classical
  by_cases hxb : x ∈ B
  · exact ⟨{x}, singleton_subset_iff.mpr hxb, ∅, empty_subset _, by simp⟩
  by_contra! hno
  have hn (U : Finset E) (hU : U ⊆ B) : x ∉ U := fun h => hxb (hU h)
  have hmore : Independent (insert x B) := by
    intro U hU' V hV' heq
    rcases subset_insert_cases hU' with hU | ⟨U, hU, rfl⟩ <;>
      rcases subset_insert_cases hV' with hV | ⟨V, hV, rfl⟩
    · exact hb U hU V hV heq
    · rw [sum_insert (hn V hV)] at heq
      exact (hno U hU V hV (sub_eq_iff_eq_add.mpr heq)).elim
    · rw [sum_insert (hn U hU)] at heq
      exact (hno V hV U hU (sub_eq_iff_eq_add.mpr heq.symm)).elim
    · rw [sum_insert (hn U hU), sum_insert (hn V hV)] at heq
      rw [hb U hU V hV (add_left_cancel heq)]
  have hle := le_dim (insert_subset hx hB) hmore
  rw [card_insert_of_notMem hxb, hc] at hle
  omega

/-- Upon adjoining x, each previous difference may stay fixed, increase
by x or decrease by x. Thus at most three times as many values occur. -/
private theorem difference_cover (B : Finset E) :
    ∃ D : Finset E, D.card ≤ 3 ^ B.card ∧
      ∀ U ⊆ B, ∀ V ⊆ B, U.sum id - V.sum id ∈ D := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨{0}, by simp, ?_⟩
    intro U hU V hV
    simp_all
  | insert x B hx ih =>
    obtain ⟨D, hD, hd⟩ := ih
    let P := D.image (fun y => x + y)
    let N := D.image (fun y => y - x)
    refine ⟨D ∪ P ∪ N, ?_, ?_⟩
    · have hp : P.card ≤ D.card := card_image_le
      have hn : N.card ≤ D.card := card_image_le
      rw [card_insert_of_notMem hx, pow_succ]
      exact (card_union_le _ _).trans
        ((Nat.add_le_add_right (card_union_le _ _) _).trans (by omega))
    have hn (U : Finset E) (hU : U ⊆ B) : x ∉ U := fun h => hx (hU h)
    intro U hU' V hV'
    rcases subset_insert_cases hU' with hU | ⟨U, hU, rfl⟩ <;>
      rcases subset_insert_cases hV' with hV | ⟨V, hV, rfl⟩
    · exact mem_union_left _ (mem_union_left _ (hd U hU V hV))
    · rw [sum_insert (hn V hV)]
      exact mem_union_right _ (mem_image.mpr ⟨_, hd U hU V hV, by simp only [id_eq]; abel⟩)
    · rw [sum_insert (hn U hU)]
      exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨_, hd U hU V hV, by simp only [id_eq]; abel⟩))
    · rw [sum_insert (hn U hU), sum_insert (hn V hV), add_sub_add_left_eq_sub]
      exact mem_union_left _ (mem_union_left _ (hd U hU V hV))

/-- A set with no zero or pair of opposites accounts for two distinct
nonzero signed sums per member of the set. -/
theorem dim_ternary (A : Finset E) (hv : ∀ i ∈ A, i ≠ 0)
    (hp : ∀ i ∈ A, ∀ j ∈ A, i ≠ -j) : 2 * A.card + 1 ≤ 3 ^ dim A := by
  classical
  obtain ⟨B, hB, hb, hc⟩ := dim_witness A
  obtain ⟨D, hD, hd⟩ := difference_cover B
  have hboth (x : E) (hx : x ∈ A) : x ∈ D ∧ -x ∈ D := by
    obtain ⟨U, hU, V, hV, he⟩ := represent hB hb hc x hx
    rw [← he, neg_sub]
    exact ⟨hd U hU V hV, hd V hV U hU⟩
  let N := A.image (fun x => -x)
  have hdis : Disjoint A N := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨y, hy, he⟩ := mem_image.mp hx'
    exact hp x hx y hy he.symm
  have hz : (0 : E) ∉ A ∪ N := by
    intro h
    rcases mem_union.mp h with h | h
    · exact hv 0 h rfl
    · obtain ⟨x, hx, he⟩ := mem_image.mp h
      exact hv x hx (neg_eq_zero.mp he)
  have hsub : insert 0 (A ∪ N) ⊆ D := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simpa using hd ∅ (empty_subset _) ∅ (empty_subset _)
    rcases mem_union.mp hx with h | h
    · exact (hboth x h).1
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      exact (hboth y hy).2
  have hcard : N.card = A.card := card_image_of_injective _ neg_injective
  have hle := (card_le_card hsub).trans hD
  rwa [card_insert_of_notMem hz, card_union_of_disjoint hdis, hcard, ← two_mul, hc] at hle

end RankDescent

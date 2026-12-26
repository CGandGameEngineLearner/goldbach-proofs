import Conjectures.TriangleLogSaving.Oe03.HiThreeCheck

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}


open scoped symmDiff

lemma injective (h : Model U Y S) (hz : (Z Y).card = 1) {i j : ℕ}
    (hi : i < 16) (hj : j < 16) (hy : Y i = Y j) : i = j := by
  have hm : 0 ∈ Z Y := mem_filter.mpr ⟨mem_range.mpr (by decide),yi0 h⟩
  have hn : i ^^^ j ∈ Z Y := mem_filter.mpr
    ⟨mem_range.mpr (lim hi hj),by rw [h.yxor _ hi _ hj,hy,Nat.xor_self]⟩
  exact Nat.xor_eq_zero_iff.mp ((card_le_one.mp hz.le) _ hn _ hm)

lemma equal_diff {a b x y : Finset ℕ} (he : a ∆ x = b ∆ y) : a ∆ b = x ∆ y := by
  ext r
  have h := Finset.ext_iff.mp he r
  simp only [mem_symmDiff] at h ⊢
  tauto

lemma xor_diff (a b : ℕ) : support (a ^^^ b) = support a ∆ support b := by
  ext r
  simp only [mem_symmDiff,support,mem_filter,Nat.testBit_xor]
  cases a.testBit r <;> cases b.testBit r <;> simp

/- Remove one coordinate from every short word. Translates by the remaining
singletons, together with the unshifted family, are then pairwise disjoint. -/
lemma sphere (h : Model U Y S) (hz : (Z Y).card = 1) : 3 ≤ (few Y 2).card := by
  by_contra! hu
  have hf (i : ℕ) (hi : i ∈ few Y 2) : ∃ j, j ∈ support (Y i) :=
    card_pos.mp (count_pos h (few_elem h hi).1 (few_elem h hi).2.2.1)
  choose! f hf using hf
  let E := S \ ((few Y 2).image f)
  let B : Finset (Finset ℕ) := insert ∅ (E.image (fun j => {j}))
  have hE := card_image_le (f:=f) (s:=few Y 2)
  have hE' : S.card ≤ E.card + 2 := by
    have hh := card_union_le E ((few Y 2).image f)
    have hs : S ⊆ E ∪ ((few Y 2).image f) := by
      intro i hi
      by_cases hd : i ∈ (few Y 2).image f
      · exact mem_union_right _ hd
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hd⟩)
    have := card_le_card hs
    omega
  have hB : B.card = E.card + 1 := by
    unfold B
    rw [card_insert_of_notMem (by simp),card_image_of_injective]
    intro i j
    simp
  have hsub (x : Finset ℕ) (hx : x ∈ B) : x ⊆ E ∧ x.card ≤ 1 := by
    rcases mem_insert.mp hx with rfl|hm
    · simp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    simp [hj]
  have hc : (L ×ˢ B).card ≤ S.powerset.card := by
    apply card_le_card_of_injOn (fun p => support (Y p.1) ∆ p.2)
    · rintro ⟨i,x⟩ hi
      obtain ⟨hi,hx⟩ := mem_product.mp hi
      apply mem_powerset.mpr
      exact symmDiff_subset_union.trans (union_subset (h.sub _ (mem_range.mp hi))
        ((hsub x hx).1.trans sdiff_subset))
    · rintro ⟨i,x⟩ hi ⟨j,y⟩ hj he
      obtain ⟨hi,hx⟩ := mem_product.mp hi
      obtain ⟨hj,hy⟩ := mem_product.mp hj
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have hd : support (Y (i ^^^ j)) = x ∆ y := by
        rw [h.yxor _ hi' _ hj',xor_diff]
        exact equal_diff he
      have hzero : Y (i ^^^ j) = 0 := by
        by_contra hn
        have hsmall : count (Y (i ^^^ j)) ≤ 2 := by
          rw [count,hd]
          exact (card_le_card symmDiff_subset_union).trans
            ((card_union_le _ _).trans (Nat.add_le_add (hsub _ hx).2 (hsub _ hy).2))
        have hm : i ^^^ j ∈ few Y 2 :=
          mem_filter.mpr ⟨mem_range.mpr (lim hi' hj'),hn,hsmall⟩
        have hm' := hf _ hm
        rw [hd] at hm'
        have hxy : x ∆ y ⊆ E := symmDiff_subset_union.trans
          (union_subset (hsub _ hx).1 (hsub _ hy).1)
        exact (mem_sdiff.mp (hxy hm')).2 (mem_image_of_mem f hm)
      have hij := injective h hz hi' hj'
        (Nat.xor_eq_zero_iff.mp (by rwa [← h.yxor _ hi' _ hj']))
      have hxy : x = y := symmDiff_eq_empty.mp (by rw [← hd,hzero]; simp [support])
      exact Prod.ext hij hxy
  rw [card_product,card_powerset,hB,L,card_range] at hc
  have hs := h.small
  have hx : 2^S.card < 16 * (S.card - 2 + 1) := by interval_cases S.card <;> decide
  omega

end O3.Hi

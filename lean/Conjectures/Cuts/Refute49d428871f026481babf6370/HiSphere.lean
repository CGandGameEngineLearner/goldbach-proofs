import Conjectures.Cuts.Refute49d428871f026481babf6370.HiFourthData

namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}

open scoped symmDiff
open O3.Hi (injective equal_diff xor_diff)

lemma no_hit (h : O3.Model U Y S) (hz : (Z Y).card = 1)
    (T : Finset ℕ) (ht : T.card ≤ 2)
    (hf : ∀ i ∈ few Y 2, ∃ j ∈ support (Y i), j ∈ T) : False := by
  let E := S \ T
  let B : Finset (Finset ℕ) := insert ∅ (E.image (fun j => {j}))
  have hE' : S.card ≤ E.card + 2 := by
    have hh := card_union_le E T
    have hs : S ⊆ E ∪ T := by
      intro i hi
      by_cases hd : i ∈ T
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
        obtain ⟨p,hm',hp⟩ := hf _ hm
        rw [hd] at hm'
        have hxy : x ∆ y ⊆ E := symmDiff_subset_union.trans
          (union_subset (hsub _ hx).1 (hsub _ hy).1)
        exact (mem_sdiff.mp (hxy hm')).2 hp
      have hij := injective h hz hi' hj'
        (Nat.xor_eq_zero_iff.mp (by rwa [← h.yxor _ hi' _ hj']))
      have hxy : x = y := symmDiff_eq_empty.mp (by rw [← hd,hzero]; simp [support])
      exact Prod.ext hij hxy
  rw [card_product,card_powerset,hB,L,card_range] at hc
  have hs := h.small
  have hx : 2^S.card < 16 * (S.card - 2 + 1) := by interval_cases S.card <;> decide
  omega

lemma three (h : O3.Model U Y S) (hz : (Z Y).card = 1) :
    ∃ a ∈ few Y 2, ∃ b ∈ few Y 2, ∃ c ∈ few Y 2,
      a < b ∧ b < c ∧ c ≠ a ^^^ b := by
  have hs := O3.Hi.sphere h hz
  let F := few Y 2
  change 3 ≤ F.card at hs
  have hF : F.Nonempty := card_pos.mp (by omega)
  let a := F.min' hF
  have ha : a ∈ F := F.min'_mem hF
  let B := F.erase a
  have hB : B.Nonempty := card_pos.mp (by unfold B;rw [card_erase_of_mem ha];omega)
  let b := B.min' hB
  have hb : b ∈ B := B.min'_mem hB
  have hba := (mem_erase.mp hb).1
  have hb' := (mem_erase.mp hb).2
  have hab : a < b := lt_of_le_of_ne (F.min'_le b hb') hba.symm
  have ha1 := O3.Hi.few_elem h ha
  have hb1 := O3.Hi.few_elem h hb'
  let G := (B.erase b).erase (a ^^^ b)
  have hG : G.Nonempty := by
    by_contra hn
    have three_mem (i : ℕ) (hi : i ∈ few Y 2) : i = a ∨ i = b ∨ i = a ^^^ b := by
      by_contra! hc
      exact hn ⟨i,mem_erase.mpr ⟨hc.2.2,mem_erase.mpr
        ⟨hc.2.1,mem_erase.mpr ⟨hc.1,hi⟩⟩⟩⟩
    have he : Y (a ^^^ b) ≠ 0 := by
      rw [h.yxor _ ha1.1 _ hb1.1]
      exact fun hh => hba (injective h hz ha1.1 hb1.1 (Nat.xor_eq_zero_iff.mp hh)).symm
    obtain ⟨x,hx⟩ := card_pos.mp (O3.Hi.count_pos h (lim ha1.1 hb1.1) he)
    obtain ⟨i,hi⟩ := card_pos.mp (O3.Hi.count_pos h ha1.1 ha1.2.2.1)
    obtain ⟨j,hj⟩ := card_pos.mp (O3.Hi.count_pos h hb1.1 hb1.2.2.1)
    have hx' := hx
    rw [h.yxor _ ha1.1 _ hb1.1,xor_diff,mem_symmDiff] at hx'
    rcases hx' with hh|hh
    · apply no_hit h hz {x,j} ((card_insert_le _ _).trans (by simp))
      intro r hr
      rcases three_mem _ hr with rfl|rfl|rfl
      · exact ⟨_,hh.1,by simp⟩
      · exact ⟨_,hj,by simp⟩
      · exact ⟨_,hx,by simp⟩
    · apply no_hit h hz {x,i} ((card_insert_le _ _).trans (by simp))
      intro r hr
      rcases three_mem _ hr with rfl|rfl|rfl
      · exact ⟨_,hi,by simp⟩
      · exact ⟨_,hh.1,by simp⟩
      · exact ⟨_,hx,by simp⟩
  obtain ⟨c,hc⟩ := hG
  obtain ⟨hcx,hc⟩ := mem_erase.mp hc
  obtain ⟨hcb,hc⟩ := mem_erase.mp hc
  exact ⟨a,ha,b,hb',c,(mem_erase.mp hc).2,hab,lt_of_le_of_ne (B.min'_le c hc) hcb.symm,hcx⟩

end RH.Hi


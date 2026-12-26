import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CoreTransport
import Conjectures.Erdos.DissociatedSevenOdds.Choose

namespace SevenOdd
open Finset

namespace Shape

def weakFours (S : ZS) : Finset ZS :=
  (S.powersetCard 4).filter (fun Q => (sums 2 Q).card = 6)

def candidates (S : ZS) : ZS :=
  let qs := weakFours S
  (qs.biUnion W).filter (fun w =>
    ((qs.filter (fun Q => w ∉ W Q)).image (fun Q => Q.sum id)).card ≤ 1)

variable {S L Q : ZS} {w h i j k l : ℤ}

lemma mem_weakFours : Q ∈ weakFours S ↔ Q ⊆ S ∧ Q.card = 4 ∧ BF Q := by
  rw [weakFours,mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,hc⟩,he⟩
    refine ⟨hs,hc,(bf_iff_pair_inj (hc.le.trans (by decide))).mpr (card_image_iff.mp ?_)⟩
    rw [card_powersetCard,hc]
    exact he
  · rintro ⟨hs,hc,hb⟩
    refine ⟨⟨hs,hc⟩,?_⟩
    rw [hb.card_sums,hc]
    decide

/-- The finite list is exhaustive because for every forced total there
is a balanced-free four having a different total. -/
lemma mem_candidates (hs : 5 ≤ S.card) (hb : Bad S w h) : w ∈ candidates S := by
  obtain ⟨Q,hQ,nQ,bQ,no⟩ := selectFour S hs h
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨Q,mem_weakFours.mpr ⟨hQ,nQ,bQ⟩,
    (hb Q hQ nQ bQ).resolve_right no⟩, ?_⟩
  have hs' : (((weakFours S).filter fun P => w ∉ W P).image (fun P => P.sum id)) ⊆ {h} := by
    intro t ht
    obtain ⟨P,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨hP,hne⟩ := mem_filter.mp hp
    obtain ⟨hP,nP,bP⟩ := mem_weakFours.mp hP
    exact mem_singleton.mpr ((hb P hP nP bP).resolve_left hne)
  exact (card_le_card hs').trans (card_singleton h).le

lemma card_candidates (hs : 5 ≤ S.card) (h : ∀ w ∈ L, ∃ v : ℤ, Bad S w v) :
    L.card ≤ (candidates S).card := by
  apply card_le_card
  intro w hw
  obtain ⟨v,hv⟩ := h w hw
  exact mem_candidates hs hv

/-- An exceptional positive shape forces an exact total even before
dividing the coordinates by their common scale. -/
lemma positive_total (hk : k ≠ 0) (hb : Bad (affine 0 k {1,3,5,7,9}) 0 h) :
    h = 22*k := by
  let Q : ZS := {1,5,7,9}
  have hs : Q ⊆ ({1,3,5,7,9} : ZS) := by decide
  have hc : Q.card = 4 := by decide
  have hf : BF Q := Choose.four_bf (by decide) (by decide) (by decide) (by decide)
  have hw : 0 ∉ W Q := by decide +kernel
  have tt : Q.sum id = 22 := by decide
  have hm := hb _ (affine_mono hs) ((card_affine hk).trans hc) ((affine_BF hk).mpr hf)
  have hz : 0 ∉ W (affine 0 k Q) := by
    rw [affine_W hk,show (0 : ℤ) = 2*0+k*0 by ring]
    simpa only [mul_zero,add_zero] using mt (mem_affine_iff (a := 2*0) (x := 0) hk).mp hw
  have he := hm.resolve_left hz
  rw [sum_affine hk,tt] at he
  omega

/-- Eight choices remain when both signs of the second magnitude occur. -/
lemma six_cases (hi : i = 1 ∨ i = -1) (hk : k = 5 ∨ k = -5)
    (hl : l = 7 ∨ l = -7) : (candidates {i,3,-3,k,l,9}).card ≤ 6 := by
  rcases hi with rfl | rfl <;> rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
    decide +kernel

/-- For five distinct magnitudes there are sixteen choices. The positive
progression is the only one requiring an additional parity argument. -/
lemma five_cases (hi : i = 1 ∨ i = -1) (hj : j = 3 ∨ j = -3)
    (hk : k = 5 ∨ k = -5) (hl : l = 7 ∨ l = -7) :
    let F : ZS := {i,j,k,l,9}
    0 ∈ candidates F → (candidates F).card ≤ (sums 2 F).card ∨ F = {1,3,5,7,9} := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> decide +kernel

end Shape
end SevenOdd

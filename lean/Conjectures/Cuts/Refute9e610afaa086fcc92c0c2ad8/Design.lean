
import Conjectures.Cuts.Refute9e610afaa086fcc92c0c2ad8.Geometry
import Conjectures.Cuts.Refute9e610afaa086fcc92c0c2ad8.Clique
import Conjectures.Cuts.Refute9e610afaa086fcc92c0c2ad8.Coding
import Conjectures.Cuts.Refute9e610afaa086fcc92c0c2ad8.Index

/- SPDX-License-Identifier: Apache-2.0
Connect the finite checks for this family to the quantifiers in KC01. -/

namespace KCOneFrame
open Finset
open Puncture (I)

lemma four : ∀ W ∈ parentsSet.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W,
    i ≠ j ∧ Disjoint (R i) (R j) := by
  intro W h
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  by_contra bad
  have ix {i : ℕ} (hi : i ∈ W) : i < 28 := mem_range.mp (sub hi)
  have idx {i : ℕ} (hi : i ∈ W) : i ∈ I := mem_range.mpr ((ix hi).trans (by decide))
  have adj {i j : ℕ} (hi : i ∈ W) (hj : j ∈ W) (ne : i ≠ j) : joined i j :=
    ⟨ne, touched (idx hi) (idx hj) (fun dis => bad ⟨i,hi,j,hj,ne,dis⟩)⟩
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ :=
    three_lt_card_iff.mp (show 3 < W.card by rw [sz]; decide)
  exact noFour ⟨a,ix ha⟩ ⟨b,ix hb⟩ (adj ha hb ab)
    ⟨c,ix hc⟩ (adj ha hc ac) (adj hb hc bc)
    ⟨d,ix hd⟩ (adj ha hd ad) (adj hb hd bd) (adj hc hd cd)

lemma siblings : ∀ i ∈ kidsSet, ∀ j ∈ kidsSet, i ≠ j → label i = label j →
    Disjoint (R i) (R j) := by
  intro i hi j hj ne he
  obtain ⟨li,ui⟩ := mem_Ico.mp hi
  obtain ⟨lj,uj⟩ := mem_Ico.mp hj
  by_contra h
  exact ne (sibling (mem_range.mpr ui) (mem_range.mpr uj) h he li lj)

lemma sizeImage : (I.image R).card = 175 := by
  rw [card_image_of_injOn distinct]
  exact card_range 175

lemma actualCuts : ∀ j ∈ I, ∃ V ∈ (range 169).powerset,
    (JR11Code.cut V).image KCOneIndex.idx = R j ∨
    (JR11Code.cut V).image KCOneIndex.idx = D \ R j :=
  KCOneIndex.encoded available coding inside

end KCOneFrame

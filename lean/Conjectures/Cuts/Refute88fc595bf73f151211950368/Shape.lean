import Conjectures.Cuts.Refute88fc595bf73f151211950368.Clique

/- SPDX-License-Identifier: Apache-2.0
The combinatorial checks below use the row lists from Rows. We use
the clique bound and sibling lemma from the adapted JR11 argument. -/

namespace KC03Frame
open Finset
open Puncture (I)

private def tableSet (i : ℕ) := (rows i).toFinset
private def tableGap (p : ℕ) :=
  tableSet p \ (((Ico 28 175).filter fun i => label i = p).biUnion tableSet)

private theorem table_eq : tableSet = R := by
  funext i
  by_cases hi : i < 175
  · exact tab (mem_range.mpr hi)
  · ext x
    simp [tableSet, rows, hi, mem, hit, rb, Puncture.mask]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 8192 in
private theorem degreeCheck :
    ∀ x ∈ D, ((range 28).filter fun p => x ∈ tableSet p).card = 3 := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 8192 in
private theorem parentCheck :
    ∀ p ∈ range 28, 11 ≤ (tableSet p).card ∧ (tableSet p).card ≤ 26 ∧
      1 ≤ (tableGap p).card ∧ (tableGap p).card ≤ 2 := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 8192 in
private theorem gapCheck :
    ((range 28).filter fun p => (tableGap p).card = 2).card = 12 := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 8192 in
private theorem kidCheck :
    ∀ i ∈ Ico 28 175, 2 ≤ (tableSet i).card ∧ (tableSet i).card ≤ 7 := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 8192 in
private theorem leakCheck :
    ∀ i ∈ Ico 28 175, ¬Disjoint (tableSet i) ((range 28).biUnion tableGap) →
      (tableSet i).card = 2 := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem shape :
    let P := range 28
    let K := Ico 28 175
    let gap := fun p => R p \ ((K.filter fun i => label i = p).biUnion R)
    (∀ i ∈ I, R i ⊆ D) ∧ (I.image R).card = 175 ∧
    (∀ x ∈ D, (P.filter fun p => x ∈ R p).card = 3) ∧
    (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (R i) (R j)) ∧
    (∀ p ∈ P, 11 ≤ (R p).card ∧ (R p).card ≤ 26 ∧
      1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
    (P.filter fun p => (gap p).card = 2).card = 12 ∧
    (∀ i ∈ K, label i ∈ P ∧ R i ⊆ R (label i) ∧ 2 ≤ (R i).card ∧ (R i).card ≤ 7) ∧
    (∀ i ∈ K, ∀ j ∈ K, i ≠ j → label i = label j → Disjoint (R i) (R j)) ∧
    (∀ i ∈ K, ¬Disjoint (R i) (P.biUnion gap) → (R i).card = 2) := by
  intro P K gap
  have hG : tableGap = gap := by
    funext p
    unfold tableGap
    rw [table_eq]
  refine ⟨fun i _ => inside i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (card_image_of_injOn distinct).trans (card_range 175)
  · simpa only [table_eq] using degreeCheck
  · intro W hW
    obtain ⟨sub,hc⟩ := mem_powersetCard.mp hW
    by_contra! hbad
    have fam : Family W := by
      constructor
      · exact sub.trans (range_mono (by decide : 28 ≤ 175))
      · intro i hi j hj
        by_cases he : i = j
        · subst j
          have hp : 11 ≤ (R i).card := by
            rw [← table_eq]
            exact (parentCheck i (sub hi)).1
          obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (R i).card)
          exact not_disjoint_iff.mpr ⟨x,hx,hx⟩
        · exact hbad i hi j hj he
      · intro i hi j hj he
        rw [low (mem_range.mp (sub hi)),low (mem_range.mp (sub hj))] at he
        exact he
    have := fam.bound
    omega
  · simpa only [hG,table_eq] using parentCheck
  · simpa only [hG,table_eq] using gapCheck
  · intro i hi
    refine ⟨mem_range.mpr (label_lt i), fun _ hx => par hx, ?_⟩
    simpa only [table_eq] using kidCheck i hi
  · intro i hi j hj hne he
    by_contra hn
    exact hne (sibling (mem_range.mpr (mem_Ico.mp hi).2) (mem_range.mpr (mem_Ico.mp hj).2)
      hn he (mem_Ico.mp hi).1 (mem_Ico.mp hj).1)
  · simpa only [hG,table_eq] using leakCheck

end KC03Frame

import Mathlib
import Conjectures.TriangleLogSaving.Oj03.Data

namespace J
open Finset
open scoped Classical

theorem tallySum (f : ℕ → Finset ℕ) : ∑ i ∈ G, tally f i ≤ (quads (row f)).card := by
  let fam := fun i : ℕ => (quads (row f)).filter fun q => q ∩ G = {i}
  have hd : (G : Set ℕ).PairwiseDisjoint fam := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro q hi hj
    have e : ({i} : Finset ℕ) = {j} :=
      (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    exact h (by simpa using e)
  change ∑ i ∈ G, (fam i).card ≤ _
  rw [← card_biUnion hd]
  apply card_le_card
  intro q h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact (mem_filter.mp hi).1

theorem narrow (f : ℕ → Finset ℕ) (hf : valid f)
    (ho : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → Disjoint (f i) (f j))
    (hc : (quads (row f)).card ≤ 798) (lb : ∀ i ∈ G, priced f i) :
    ∀ i ∈ G, ∃ q ∈ thin i, f i = q.toFinset := by
  let left := fun i => total i (f i)
  let right := fun i => 32 * tally f i + off i
  have hd : (G : Set ℕ).PairwiseDisjoint f := fun i hi j hj => ho i hi j hj
  have la : ∑ i ∈ G, left i = 27461 := by
    change ∑ i ∈ G, (base i + ∑ x ∈ f i, price x) = _
    rw [sum_add_distrib, ← sum_biUnion hd, hf.1]
    decide +kernel
  have ra : ∑ i ∈ G, right i ≤ 27471 := by
    change ∑ i ∈ G, (32 * tally f i + off i) ≤ _
    rw [sum_add_distrib, ← mul_sum, show ∑ i ∈ G, off i = 1935 by decide +kernel]
    have hi := (tallySum f).trans hc
    omega
  intro i hi
  apply (lb i hi).2
  have rest : ∑ j ∈ G.erase i, left j ≤ ∑ j ∈ G.erase i, right j :=
    sum_le_sum fun j hj => (lb j (mem_erase.mp hj).2).1
  rw [← sum_erase_add _ _ hi] at la ra
  change right i ≤ left i + 10
  omega

end J

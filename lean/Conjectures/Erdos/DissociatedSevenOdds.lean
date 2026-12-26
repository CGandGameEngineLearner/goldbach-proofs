import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.Orient

/-!
# Seven distinct-sum entries among thirty-three positive odds

The bound F(6) ≤ 32 is a target of the parity-fiber approach to Erdős 963.
See Plasma AI, *Dissociated subsets*, in the section on exact gaps:
https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch .

This proof treats mixed positive odd residues and has no bound on magnitude.
Core defines balanced subset-sum separation. Choose and Count select and
count obstructions. Residue interprets them as subset-sum collisions.
CoreClasses assembles the class bounds, then Orient transports changes of
sign back to the original integers. The last restriction gives exactly seven.
-/

theorem Conjectures.Erdos.DissociatedSevenOdds : (by
  classical
  exact ∀ S : Finset ℤ, (∀ x ∈ S, 0 < x ∧ Odd x) → 33 ≤ S.card →
    ∃ T ⊆ S, T.card = 7 ∧ ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B) := by
  classical
  intro S hodd hsize
  by_contra h
  have hs : SevenOdd.Small S 6 := by
    intro U hU hi
    by_contra! hu
    obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq (show 7 ≤ U.card by omega)
    exact h ⟨T,hT.trans hU,ht,fun A hA B hB => hi A (hA.trans hT) B (hB.trans hT)⟩
  have := SevenOdd.odd_six S hodd hs
  omega

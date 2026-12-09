import Erdos963PredecessorEight

namespace Erdos963.OrderedAffine

private def sevenUnitPoints : Finset ℤ := {1,17,33,49,65,81,97}

private def distinctTotals (D : Finset ℤ) : ℕ :=
  (D.powerset.image (fun A => ∑ x ∈ A,x)).card

private theorem ordinary_count {D : Finset ℤ} (h : AddDissociated (D : Set ℤ)) :
    distinctTotals D=2^D.card := by
  rw [← Finset.card_powerset]
  apply Finset.card_image_of_injOn
  intro A hA B hB he
  have sa := Finset.mem_powerset.mp hA
  have sb := Finset.mem_powerset.mp hB
  exact h sa sb he

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem seven_with_predecessor : ∀ D ∈ (insert 11 sevenUnitPoints).powersetCard 6,
    distinctTotals D<64 := by decide +kernel

/-- Seven points of residue one modulo sixteen can coexist with an
eleventh-residue predecessor while every six-subset has a repeated sum. -/
theorem predecessor_threshold_seven_counterexample :
    ∃ (S : Finset ℤ) (z : ℤ), S.card=7 ∧ (∀ x∈S,(x:ZMod 16)=1) ∧
      (z:ZMod 16)= -5 ∧ (∀ x∈insert z S, 0<x) ∧
      ∀ D ⊆ insert z S, D.card=6 → ¬AddDissociated (D : Set ℤ) := by
  refine ⟨sevenUnitPoints,11,by decide,by decide,by decide,by decide,?_⟩
  intro D hD hcard ha
  have h := seven_with_predecessor _ (Finset.mem_powersetCard.mpr ⟨hD,hcard⟩)
  rw [ordinary_count ha,hcard] at h
  norm_num at h

#print axioms predecessor_threshold_seven_counterexample

end Erdos963.OrderedAffine

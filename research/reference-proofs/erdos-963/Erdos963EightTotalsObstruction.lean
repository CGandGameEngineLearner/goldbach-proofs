import Erdos963Fourteen

namespace Erdos963.OrderedAffine

private def pairTotalCount (D : Finset ℤ) : ℕ :=
  ((D.powersetCard 2).image (fun s => ∑ x ∈ s,x)).card

private theorem pair_count {D : Finset ℤ} (ha : IntegerAffineSet D) :
    pairTotalCount D = D.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  apply Finset.card_image_of_injOn
  intro A hA B hB hsum
  obtain ⟨hmA,hcA⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨hmB,hcB⟩ := Finset.mem_powersetCard.mp hB
  exact ha A hmA B hmB (hcA.trans hcB.symm) hsum

set_option maxRecDepth 20000 in
private theorem checked_interval : ∀ D ∈ (Finset.Icc (0:ℤ) 7).powersetCard 5,
    pairTotalCount D=10 → D={0,1,2,4,7} ∨ D={0,3,5,6,7} := by decide +kernel

/-- In the eight consecutive integers 0 through 7, the only possible affine
five-sets are the pair of sets with total sums 14 and 21. -/
theorem eight_interval_only_two {D : Finset ℤ} (hD : D⊆Finset.Icc 0 7)
    (hk : D.card=5) (ha : IntegerAffineSet D) : D={0,1,2,4,7} ∨ D={0,3,5,6,7} := by
  apply checked_interval _ (Finset.mem_powersetCard.mpr ⟨hD,hk⟩)
  rw [pair_count ha,hk]
  decide

/-- Seven consecutive integers 0 through 6 contain no affine five-set. -/
theorem seven_interval_no_five {D : Finset ℤ} (hD : D⊆Finset.Icc 0 6) (hk : D.card=5) :
    ¬IntegerAffineSet D := by
  intro ha
  have sub : D⊆Finset.Icc 0 7 := by
    intro x hx
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp (hD hx)
    exact Finset.mem_Icc.mpr ⟨hl,by omega⟩
  have h7 : (7:ℤ)∈D := by
    rcases eight_interval_only_two sub hk ha with rfl|rfl <;> simp
  obtain ⟨_,hi⟩ := Finset.mem_Icc.mp (hD h7)
  omega

#print axioms eight_interval_only_two
#print axioms seven_interval_no_five

end Erdos963.OrderedAffine

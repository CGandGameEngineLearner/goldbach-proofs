import Conjectures.TriangleLogSaving.Gv03.Grid

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace CellP

private theorem subsets (n a Q k z : ℕ) :
    (choices Q a k).filter (fun S => good (oddP (boundP n)) (step n) a S z) =
      (hits n a Q z).powersetCard k := by
  ext S
  rw [choices, hits, mem_filter, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨⟨hS, hk⟩, hg⟩
    refine ⟨fun b hb => mem_filter.mpr ⟨hS hb, ?_⟩, hk⟩
    intro p hp c hc
    rw [mem_singleton.mp hc]
    exact hg p hp b hb
  · rintro ⟨hS, hk⟩
    refine ⟨⟨fun b hb => (mem_filter.mp (hS hb)).1, hk⟩, ?_⟩
    intro p hp b hb
    exact (mem_filter.mp (hS hb)).2 p hp b (mem_singleton_self b)

theorem bin (n a Q k l u : ℕ) :
    (∑ z ∈ Ico l u, tw z * ((hits n a Q z).card.choose k : ℝ)) =
    ∑ S ∈ choices Q a k,
      ∑ z ∈ (Ico l u).filter (good (oddP (boundP n)) (step n) a S), tw z := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter, subsets, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

end CellP

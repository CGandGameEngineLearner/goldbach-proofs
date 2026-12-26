import Conjectures.TriangleLogSaving.Pb06.Master
import Conjectures.TriangleLogSaving.Pb06.SafetyNorm
import Conjectures.TriangleLogSaving.Ow05.Upper

namespace F.Cup.PB06
open Finset

/- The 15 old cuts, read in the canonical orientation of the inventory. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
theorem masterMember : ∀ i ∈ masterIx, normRow i ∈ inserted ∪ fixedThree := by
  decide +kernel

/-- A parity witness for a new cut is a list of retained rows whose
symmetric difference is that cut. -/
private theorem certified (i : ℕ) (s : List ℕ)
    (hs : ∀ j ∈ s, j = 176 ∨ j ∈ I \ L)
    (he : extra i = lawSum s)
    (hc : lawWt (extra i) ≤ 85)
    (hb : ∀ j ∈ I \ L, code j % 2^171 ≠ extra i % 2^171) :
    small (normRow i) ∧ ok (normRow i) := by
  have hw : (paint (extra i)).card ≤ 85 := (lawWt_eq _).trans_le hc
  rw [normRow, ite_eq_left hw]
  refine ⟨⟨filter_subset _ _, ?_, hw⟩, ?_⟩
  · intro h
    obtain ⟨j,hj,heq⟩ := mem_image.mp h
    exact hb j hj (Upper15.paint_eq (x := code j) heq)
  · rw [he]
    exact lawSum_ok s hs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem legal (i : ℕ) (hi : i ∈ insert 1848 (insert 2639 masterIx)) :
    small (normRow i) ∧ ok (normRow i) := by
  rw [mem_insert, mem_insert] at hi
  rcases hi with rfl | rfl | h
  · apply certified 1848 [17,36,40,69,73,78,82,107] <;> decide +kernel
  · apply certified 2639 [0,2,4,5,6,7,9,11,12,13,14,19,26,27,29,32,34,36,38,41,43,50,52,59,
      62,64,66,75,76,77,78,79,81,83,86,87,88,89,90,92,95,98,111,112,115,122,125,128,
      131,132,133,134,142,145,148,149,150,153,154,155,159,160,161,163,165,166,167,168,
      170,171] <;> decide +kernel
  · exact legal15 _ (masterMember i h)

end F.Cup.PB06

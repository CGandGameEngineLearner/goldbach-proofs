import Conjectures.TriangleLogSaving.Nx04.Batch0
import Conjectures.TriangleLogSaving.Nx04.Batch1
import Conjectures.TriangleLogSaving.Nx04.Batch2
import Conjectures.TriangleLogSaving.Nx04.Batch3
import Conjectures.TriangleLogSaving.Nx04.Batch4
import Conjectures.TriangleLogSaving.Nx04.Batch5
import Conjectures.TriangleLogSaving.Nx04.Batch6
import Conjectures.TriangleLogSaving.Nx04.Batch7
import Conjectures.TriangleLogSaving.Nx04.Batch8
import Conjectures.TriangleLogSaving.Nx04.Batch9
import Conjectures.TriangleLogSaving.Nx04.Batch10
import Conjectures.TriangleLogSaving.Nx04.Batch13
import Conjectures.TriangleLogSaving.Nx04.Batch15
import Conjectures.TriangleLogSaving.Nx04.Batch17
import Conjectures.TriangleLogSaving.Nx04.Batch20
import Conjectures.TriangleLogSaving.Nx04.Batch26

namespace XFour
open Finset

lemma roots : ∀ i ∈ I, root i := by
  intro i hi
  have lt : i < 175 := mem_range.mp hi
  by_cases h0 : i = 0
  · exact h0.symm ▸ pass0
  by_cases h1 : i = 1
  · exact h1.symm ▸ pass1
  by_cases h2 : i = 2
  · exact h2.symm ▸ pass2
  by_cases h3 : i = 3
  · exact h3.symm ▸ pass3
  by_cases h4 : i = 4
  · exact h4.symm ▸ pass4
  by_cases h5 : i = 5
  · exact h5.symm ▸ pass5
  by_cases h6 : i = 6
  · exact h6.symm ▸ pass6
  by_cases h7 : i = 7
  · exact h7.symm ▸ pass7
  by_cases h8 : i = 8
  · exact h8.symm ▸ pass8
  by_cases h9 : i = 9
  · exact h9.symm ▸ pass9
  by_cases h10 : i = 10
  · exact h10.symm ▸ pass10
  by_cases h11 : i = 11
  · exact h11.symm ▸ pass11
  by_cases h12 : i = 12
  · exact h12.symm ▸ pass12
  by_cases h13 : i = 13
  · exact h13.symm ▸ pass13
  by_cases h14 : i = 14
  · exact h14.symm ▸ pass14
  by_cases h15 : i = 15
  · exact h15.symm ▸ pass15
  by_cases h16 : i = 16
  · exact h16.symm ▸ pass16
  by_cases h17 : i = 17
  · exact h17.symm ▸ pass17
  by_cases h18 : i = 18
  · exact h18.symm ▸ pass18
  by_cases h19 : i = 19
  · exact h19.symm ▸ pass19
  by_cases h20 : i = 20
  · exact h20.symm ▸ pass20
  by_cases h21 : i = 21
  · exact h21.symm ▸ pass21
  by_cases h22 : i = 22
  · exact h22.symm ▸ pass22
  by_cases h23 : i = 23
  · exact h23.symm ▸ pass23
  by_cases h24 : i = 24
  · exact h24.symm ▸ pass24
  by_cases h25 : i = 25
  · exact h25.symm ▸ pass25
  by_cases h26 : i = 26
  · exact h26.symm ▸ pass26
  by_cases h27 : i = 27
  · exact h27.symm ▸ pass27
  by_cases h : i < 53
  · have u := pass28 ⟨i-28,by omega⟩
    change root (28+(i-28)) at u
    rwa [show 28+(i-28) = i by omega] at u
  have u := pass53 ⟨i-53,by omega⟩
  change root (53+(i-53)) at u
  rwa [show 53+(i-53) = i by omega] at u

end XFour

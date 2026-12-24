import Conjectures.TriangleLogSaving.Nx06.BothBatch0
import Conjectures.TriangleLogSaving.Nx06.BothBatch3
import Conjectures.TriangleLogSaving.Nx06.BothBatch5
import Conjectures.TriangleLogSaving.Nx06.BothBatch7
import Conjectures.TriangleLogSaving.Nx06.BothBatch8
import Conjectures.TriangleLogSaving.Nx06.BothBatch10
import Conjectures.TriangleLogSaving.Nx06.BothBatch14
import Conjectures.TriangleLogSaving.Nx06.BothBatch18
import Conjectures.TriangleLogSaving.Nx06.BothBatch25
namespace XCut
open Finset
lemma roots : ∀ i ∈ I, goodRoot i = true := by
  intro i hi
  have lt : i < 177 := mem_range.mp hi
  by_cases h0 : i = 0
  · exact h0.symm ▸ root0
  by_cases h1 : i = 1
  · exact h1.symm ▸ root1
  by_cases h2 : i = 2
  · exact h2.symm ▸ root2
  by_cases h3 : i = 3
  · exact h3.symm ▸ root3
  by_cases h4 : i = 4
  · exact h4.symm ▸ root4
  by_cases h5 : i = 5
  · exact h5.symm ▸ root5
  by_cases h6 : i = 6
  · exact h6.symm ▸ root6
  by_cases h7 : i = 7
  · exact h7.symm ▸ root7
  by_cases h8 : i = 8
  · exact h8.symm ▸ root8
  by_cases h9 : i = 9
  · exact h9.symm ▸ root9
  by_cases h10 : i = 10
  · exact h10.symm ▸ root10
  by_cases h11 : i = 11
  · exact h11.symm ▸ root11
  by_cases h12 : i = 12
  · exact h12.symm ▸ root12
  by_cases h13 : i = 13
  · exact h13.symm ▸ root13
  by_cases h14 : i = 14
  · exact h14.symm ▸ root14
  by_cases h15 : i = 15
  · exact h15.symm ▸ root15
  by_cases h16 : i = 16
  · exact h16.symm ▸ root16
  by_cases h17 : i = 17
  · exact h17.symm ▸ root17
  by_cases h18 : i = 18
  · exact h18.symm ▸ root18
  by_cases h19 : i = 19
  · exact h19.symm ▸ root19
  by_cases h20 : i = 20
  · exact h20.symm ▸ root20
  by_cases h21 : i = 21
  · exact h21.symm ▸ root21
  by_cases h22 : i = 22
  · exact h22.symm ▸ root22
  by_cases h23 : i = 23
  · exact h23.symm ▸ root23
  by_cases h24 : i = 24
  · exact h24.symm ▸ root24
  by_cases h25 : i = 25
  · exact h25.symm ▸ root25
  by_cases h26 : i = 26
  · exact h26.symm ▸ root26
  by_cases h27 : i = 27
  · exact h27.symm ▸ root27
  by_cases lo : i < 96
  · have u := roots28 ⟨i-28,by omega⟩
    change goodRoot (28+(i-28)) = true at u
    rwa [show 28+(i-28) = i by omega] at u
  have u := roots96 ⟨i-96,by omega⟩
  change goodRoot (96+(i-96)) = true at u
  rwa [show 96+(i-96) = i by omega] at u
end XCut

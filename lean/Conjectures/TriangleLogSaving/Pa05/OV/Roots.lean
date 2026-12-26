import Conjectures.TriangleLogSaving.Pa05.OV.Pass0
import Conjectures.TriangleLogSaving.Pa05.OV.Pass5
import Conjectures.TriangleLogSaving.Pa05.OV.Pass9
import Conjectures.TriangleLogSaving.Pa05.OV.Pass14

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

lemma roots : ∀ i ∈ I, root i := by
  intro i hi
  have lt : i < 181 := mem_range.mp hi
  by_cases h0 : i = 0
  · exact h0.symm ▸ good0
  by_cases h1 : i = 1
  · exact h1.symm ▸ good1
  by_cases h2 : i = 2
  · exact h2.symm ▸ good2
  by_cases h3 : i = 3
  · exact h3.symm ▸ good3
  by_cases h4 : i = 4
  · exact h4.symm ▸ good4
  by_cases h5 : i = 5
  · exact h5.symm ▸ good5
  by_cases h6 : i = 6
  · exact h6.symm ▸ good6
  by_cases h7 : i = 7
  · exact h7.symm ▸ good7
  by_cases h8 : i = 8
  · exact h8.symm ▸ good8
  by_cases h9 : i = 9
  · exact h9.symm ▸ good9
  by_cases h10 : i = 10
  · exact h10.symm ▸ good10
  by_cases h11 : i = 11
  · exact h11.symm ▸ good11
  by_cases h12 : i = 12
  · exact h12.symm ▸ good12
  by_cases h13 : i = 13
  · exact h13.symm ▸ good13
  by_cases h14 : i = 14
  · exact h14.symm ▸ good14
  by_cases h15 : i = 15
  · exact h15.symm ▸ good15
  by_cases h16 : i = 16
  · exact h16.symm ▸ good16
  by_cases h17 : i = 17
  · exact h17.symm ▸ good17
  by_cases h18 : i = 18
  · exact h18.symm ▸ good18
  by_cases h19 : i = 19
  · exact h19.symm ▸ good19
  by_cases h20 : i = 20
  · exact h20.symm ▸ good20
  by_cases h21 : i = 21
  · exact h21.symm ▸ good21
  by_cases h22 : i = 22
  · exact h22.symm ▸ good22
  by_cases h23 : i = 23
  · exact h23.symm ▸ good23
  by_cases h24 : i = 24
  · exact h24.symm ▸ good24
  by_cases h25 : i = 25
  · exact h25.symm ▸ good25
  by_cases h26 : i = 26
  · exact h26.symm ▸ good26
  by_cases h27 : i = 27
  · exact h27.symm ▸ good27
  have u := good28 ⟨i-28,by omega⟩
  change root (28+(i-28)) at u
  rwa [show 28+(i-28) = i by omega] at u

end XFour

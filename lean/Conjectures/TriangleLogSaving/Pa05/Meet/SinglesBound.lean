import Conjectures.TriangleLogSaving.Pa05.Meet.Singles0
import Conjectures.TriangleLogSaving.Pa05.Meet.Singles5
import Conjectures.TriangleLogSaving.Pa05.Meet.Singles10

/- SPDX-License-Identifier: Apache-2.0
   Exact lower bounds checked for all forty-two repairs. -/
namespace CollisionSpan
open XFour Finset
namespace Single

lemma all_cases (k : ℕ) (hk : k ∈ range 42) : covered k := by
  have h := mem_range.mp hk
  by_cases h0 : k = 0
  · exact h0.symm ▸ success0
  by_cases h1 : k = 1
  · exact h1.symm ▸ success1
  by_cases h2 : k = 2
  · exact h2.symm ▸ success2
  by_cases h3 : k = 3
  · exact h3.symm ▸ success3
  by_cases h4 : k = 4
  · exact h4.symm ▸ success4
  by_cases h5 : k = 5
  · exact h5.symm ▸ success5
  by_cases h6 : k = 6
  · exact h6.symm ▸ success6
  by_cases h7 : k = 7
  · exact h7.symm ▸ success7
  by_cases h8 : k = 8
  · exact h8.symm ▸ success8
  by_cases h9 : k = 9
  · exact h9.symm ▸ success9
  by_cases h10 : k = 10
  · exact h10.symm ▸ success10
  by_cases h11 : k = 11
  · exact h11.symm ▸ success11
  by_cases h12 : k = 12
  · exact h12.symm ▸ success12
  by_cases h13 : k = 13
  · exact h13.symm ▸ success13
  by_cases h14 : k = 14
  · exact h14.symm ▸ success14
  by_cases h15 : k = 15
  · exact h15.symm ▸ success15
  by_cases h16 : k = 16
  · exact h16.symm ▸ success16
  by_cases h17 : k = 17
  · exact h17.symm ▸ success17
  by_cases h18 : k = 18
  · exact h18.symm ▸ success18
  by_cases h19 : k = 19
  · exact h19.symm ▸ success19
  by_cases h20 : k = 20
  · exact h20.symm ▸ success20
  by_cases h21 : k = 21
  · exact h21.symm ▸ success21
  by_cases h22 : k = 22
  · exact h22.symm ▸ success22
  by_cases h23 : k = 23
  · exact h23.symm ▸ success23
  by_cases h24 : k = 24
  · exact h24.symm ▸ success24
  by_cases h25 : k = 25
  · exact h25.symm ▸ success25
  by_cases h26 : k = 26
  · exact h26.symm ▸ success26
  by_cases h27 : k = 27
  · exact h27.symm ▸ success27
  by_cases h28 : k = 28
  · exact h28.symm ▸ success28
  by_cases h29 : k = 29
  · exact h29.symm ▸ success29
  by_cases h30 : k = 30
  · exact h30.symm ▸ success30
  by_cases h31 : k = 31
  · exact h31.symm ▸ success31
  by_cases h32 : k = 32
  · exact h32.symm ▸ success32
  by_cases h33 : k = 33
  · exact h33.symm ▸ success33
  by_cases h34 : k = 34
  · exact h34.symm ▸ success34
  by_cases h35 : k = 35
  · exact h35.symm ▸ success35
  by_cases h36 : k = 36
  · exact h36.symm ▸ success36
  by_cases h37 : k = 37
  · exact h37.symm ▸ success37
  by_cases h38 : k = 38
  · exact h38.symm ▸ success38
  by_cases h39 : k = 39
  · exact h39.symm ▸ success39
  by_cases h40 : k = 40
  · exact h40.symm ▸ success40
  by_cases h41 : k = 41
  · exact h41.symm ▸ success41

  omega

end Single
theorem one_lower (checks : ∀ k ∈ range 42, criterion k) (k : ℕ) (hk : k ∈ range 42) :
    (basisIds k).card ≤ Module.finrank ℝ (one k) :=
  Single.sound k (checks k hk) (Single.all_cases k hk)

end CollisionSpan

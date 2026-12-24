import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P17
import Conjectures.TriangleLogSaving.Kb03.Q3
import Conjectures.TriangleLogSaving.Kb03.Q4
import Conjectures.TriangleLogSaving.Kb03.Q5

namespace OnePoint
open Finset Extra

lemma rank_ready : Passed := by
  intro i hi
  have hi : i < 176 := mem_range.mp hi
  by_cases h0 : i < 1
  · exact cover packed0 (by omega) h0
  by_cases h1 : i < 2
  · exact cover packed1 (by omega) h1
  by_cases h2 : i < 3
  · exact cover packed2 (by omega) h2
  by_cases h3 : i < 4
  · exact cover packed3 (by omega) h3
  by_cases h4 : i < 5
  · exact cover packed4 (by omega) h4
  by_cases h5 : i < 6
  · exact cover packed5 (by omega) h5
  by_cases h6 : i < 8
  · exact cover packed6 (by omega) h6
  by_cases h7 : i < 11
  · exact cover packed7 (by omega) h7
  by_cases h8 : i < 17
  · exact cover packed8 (by omega) h8
  by_cases h9 : i < 69
  · exact cover packed9 (by omega) h9
  by_cases h10 : i < 89
  · exact cover packed10 (by omega) h10
  by_cases h11 : i < 99
  · exact cover packed11 (by omega) h11
  by_cases h12 : i < 117
  · exact cover packed12 (by omega) h12
  by_cases h13 : i < 130
  · exact cover packed13 (by omega) h13
  by_cases h14 : i < 145
  · exact cover packed14 (by omega) h14
  by_cases h15 : i < 168
  · exact cover packed15 (by omega) h15
  by_cases h16 : i < 173
  · exact cover packed16 (by omega) h16
  exact cover packed17 (by omega) hi

lemma safe_ready : Safe := by
  intro i hi
  by_cases h0 : i < 1
  · exact joinAreas region0 (by omega) h0
  by_cases h1 : i < 3
  · exact joinAreas region1 (by omega) h1
  by_cases h2 : i < 4
  · exact joinAreas region2 (by omega) h2
  by_cases h3 : i < 5
  · exact joinAreas region3 (by omega) h3
  by_cases h4 : i < 6
  · exact joinAreas region4 (by omega) h4
  by_cases h5 : i < 7
  · exact joinAreas region5 (by omega) h5
  by_cases h6 : i < 10
  · exact joinAreas region6 (by omega) h6
  by_cases h7 : i < 13
  · exact joinAreas region7 (by omega) h7
  by_cases h8 : i < 16
  · exact joinAreas region8 (by omega) h8
  by_cases h9 : i < 19
  · exact joinAreas region9 (by omega) h9
  by_cases h10 : i < 24
  · exact joinAreas region10 (by omega) h10
  exact joinAreas region11 (by omega) hi

lemma pairs_ready : Solos := by
  intro x hx
  rw [show rows 175 = [76,85,88,91,105,109] by decide +kernel] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact pair0
  · exact pair1
  · exact pair2
  · exact pair3
  · exact pair4
  · exact pair5

end OnePoint

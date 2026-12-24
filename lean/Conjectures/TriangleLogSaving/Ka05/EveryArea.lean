import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Area8

namespace RepairFamily
open Finset Extra
open JRSeven (D)

theorem all_areas : Safe := by
  intro i hi
  by_cases h0 : i < 3
  · exact combine area0 (by omega) h0
  by_cases h1 : i < 6
  · exact combine area1 (by omega) h1
  by_cases h2 : i < 9
  · exact combine area2 (by omega) h2
  by_cases h3 : i < 12
  · exact combine area3 (by omega) h3
  by_cases h4 : i < 15
  · exact combine area4 (by omega) h4
  by_cases h5 : i < 18
  · exact combine area5 (by omega) h5
  by_cases h6 : i < 22
  · exact combine area6 (by omega) h6
  by_cases h7 : i < 26
  · exact combine area7 (by omega) h7
  by_cases h8 : i < 38
  · exact combine area8 (by omega) h8
  omega

end RepairFamily

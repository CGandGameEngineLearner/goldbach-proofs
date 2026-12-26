import Conjectures.TriangleLogSaving.Pb06.Inv0
import Conjectures.TriangleLogSaving.Pb06.Inv44
import Conjectures.TriangleLogSaving.Pb06.Inv88
import Conjectures.TriangleLogSaving.Pb06.Inv132


/- Adapted from the-little-bee's Apache-2.0 Ow01 proof, commit 5d8301ba4,
lean/Conjectures/TriangleLogSaving/Ow01.lean and Ow01/{Frame,Triangles,Minors}.lean
in https://github.com/CGandGameEngineLearner/goldbach-proofs.
Changes for Pb06: a common 171-row inverse and a parametric certificate for
183 rows, with new graph, relation and minor checks for each of four families. -/

namespace PBGuard
open Finset

theorem ouHaveSpan : ∀ x < 171, ouSpan x := by
  intro x hx
  by_cases h : x < 44
  · exact ouInv_sound ouIV0 x (by omega) (by omega)
  by_cases h' : x < 88
  · exact ouInv_sound ouIV44 x (by omega) (by omega)
  by_cases h'' : x < 132
  · exact ouInv_sound ouIV88 x (by omega) (by omega)
  exact ouInv_sound ouIV132 x (by omega) (by omega)

theorem sharedFull (t : ℕ) (ht : ∀ i < 171, ouRM t i = ouRM tbl0 i)
    (w : ℕ → ℝ) (hw : ∀ i < 171, ouLin (ouRow t i) w = 0) :
    ∀ x ∈ range 171, w x = 0 := by
  apply ouDot_full ouHaveSpan w
  intro i hi
  have he : ouRow t i = ouRow tbl0 i := by unfold ouRow; rw [ht i hi]
  exact he ▸ hw i hi

end PBGuard

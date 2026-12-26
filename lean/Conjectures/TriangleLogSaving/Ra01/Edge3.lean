import Conjectures.TriangleLogSaving.Ra01.Edges

namespace RAOne

open Finset PhaseRows JR11Code JG11 Conjectures.TriangleLogSaving.Rg01Aux
  Ra05Aux Ra05Graph Ra05Data Ra05Bridge
open scoped Classical

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem check3 : edgeCheck 37 clsTags3 gMasks3 = true := by
  decide +kernel

theorem small3 {i j : Fin 37} (h : G3 i j = true) :
    small (clsList3.getD i.val 0) (clsList3.getD j.val 0) :=
  small_of_graph cert3.1 cert3.2.1 cert_gt_ok.2.2.2 check3 h

end RAOne

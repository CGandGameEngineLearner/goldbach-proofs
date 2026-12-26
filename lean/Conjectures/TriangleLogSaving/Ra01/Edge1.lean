import Conjectures.TriangleLogSaving.Ra01.Edges

namespace RAOne

open Finset PhaseRows JR11Code JG11 Conjectures.TriangleLogSaving.Rg01Aux
  Ra05Aux Ra05Graph Ra05Data Ra05Bridge
open scoped Classical

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem check1 : edgeCheck 43 clsTags1 gMasks1 = true := by
  decide +kernel

theorem small1 {i j : Fin 43} (h : G1 i j = true) :
    small (clsList1.getD i.val 0) (clsList1.getD j.val 0) :=
  small_of_graph cert1.1 cert1.2.1 cert_gt_ok.2.1 check1 h

end RAOne

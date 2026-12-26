import Conjectures.TriangleLogSaving.Ra01.Edges

namespace RAOne

open Finset PhaseRows JR11Code JG11 Conjectures.TriangleLogSaving.Rg01Aux
  Ra05Aux Ra05Graph Ra05Data Ra05Bridge
open scoped Classical

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem check2 : edgeCheck 43 clsTags2 gMasks2 = true := by
  decide +kernel

theorem small2 {i j : Fin 43} (h : G2 i j = true) :
    small (clsList2.getD i.val 0) (clsList2.getD j.val 0) :=
  small_of_graph cert2.1 cert2.2.1 cert_gt_ok.2.2.1 check2 h

end RAOne

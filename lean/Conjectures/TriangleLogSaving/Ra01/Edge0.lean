import Conjectures.TriangleLogSaving.Ra01.Edges

namespace RAOne

open Finset PhaseRows JR11Code JG11 Conjectures.TriangleLogSaving.Rg01Aux
  Ra05Aux Ra05Graph Ra05Data Ra05Bridge
open scoped Classical

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem check0 : edgeCheck 48 clsTags0 gMasks0 = true := by
  decide +kernel

theorem small0 {i j : Fin 48} (h : G0 i j = true) :
    small (clsList0.getD i.val 0) (clsList0.getD j.val 0) :=
  small_of_graph cert0.1 cert0.2.1 cert_gt_ok.1 check0 h

end RAOne

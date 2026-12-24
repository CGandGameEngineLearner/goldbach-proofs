import Conjectures.TriangleLogSaving.Kt04.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root26 : ∀ i : Fin 36, goodRoot (52+i.val) = true := by decide +kernel

end KAO

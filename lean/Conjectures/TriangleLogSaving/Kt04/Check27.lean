import Conjectures.TriangleLogSaving.Kt04.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root27 : ∀ i : Fin 43, goodRoot (88+i.val) = true := by decide +kernel

end KAO

import Conjectures.TriangleLogSaving.Ku04.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root28 : ∀ i : Fin 44, goodRoot (131+i.val) = true := by decide +kernel

end KAO

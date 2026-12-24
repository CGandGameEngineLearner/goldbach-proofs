import Conjectures.TriangleLogSaving.Kc05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root15 : ∀ i : Fin 1, goodRoot (15+i.val) = true := by decide +kernel

end KAO

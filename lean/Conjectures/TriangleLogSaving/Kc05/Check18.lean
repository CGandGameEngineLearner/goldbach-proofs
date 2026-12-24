import Conjectures.TriangleLogSaving.Kc05.Groups

namespace KAO
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root18 : ∀ i : Fin 1, goodRoot (18+i.val) = true := by decide +kernel

end KAO

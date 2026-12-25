import Conjectures.TriangleLogSaving.Ob02.NxData
namespace OBTwo
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma slota : ∀ i : Fin 12, ∀ x : Fin 171, (x.val ∈ L i.val ↔ slot i.val x.val) := by decide +kernel
end OBTwo

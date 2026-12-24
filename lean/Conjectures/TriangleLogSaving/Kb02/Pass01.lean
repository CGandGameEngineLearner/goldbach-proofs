import Conjectures.TriangleLogSaving.Kb02.Pair
namespace Extra
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma passRow01 : ∀ z : Fin 7, pairRow (7 + z.val) = true := by decide +kernel
end Extra

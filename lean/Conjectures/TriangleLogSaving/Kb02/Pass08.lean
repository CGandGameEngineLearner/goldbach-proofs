import Conjectures.TriangleLogSaving.Kb02.Pair
namespace Extra
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma passRow08 : ∀ z : Fin 11, pairRow (64 + z.val) = true := by decide +kernel
end Extra

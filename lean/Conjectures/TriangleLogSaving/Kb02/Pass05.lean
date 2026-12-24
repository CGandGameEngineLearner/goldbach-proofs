import Conjectures.TriangleLogSaving.Kb02.Pair
namespace Extra
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma passRow05 : ∀ z : Fin 8, pairRow (37 + z.val) = true := by decide +kernel
end Extra

import Conjectures.TriangleLogSaving.Kb02.Screen
namespace Extra
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma safe08 : ∀ z : Fin 3, safeRow (11 + z.val) = true := by decide +kernel
end Extra

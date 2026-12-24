import Conjectures.TriangleLogSaving.Kb02.Screen
namespace Extra
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma safe14 : ∀ z : Fin 1, safeRow (20 + z.val) = true := by decide +kernel
end Extra

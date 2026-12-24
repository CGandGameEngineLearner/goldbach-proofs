import Conjectures.TriangleLogSaving.Kb02.Wind
namespace Extra
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma rootPass09 : ∀ z : Fin 3, rootTest (10 + z.val) = true := by decide +kernel
end Extra

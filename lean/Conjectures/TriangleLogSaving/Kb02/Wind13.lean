import Conjectures.TriangleLogSaving.Kb02.Wind
namespace Extra
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma rootPass13 : ∀ z : Fin 14, rootTest (52 + z.val) = true := by decide +kernel
end Extra

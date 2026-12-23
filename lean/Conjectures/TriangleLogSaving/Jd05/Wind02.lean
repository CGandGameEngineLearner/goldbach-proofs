import Conjectures.TriangleLogSaving.Jd05.Wind
namespace Extra
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma rootPass02 : ∀ z : Fin 1, rootTest (2 + z.val) = true := by decide +kernel
end Extra

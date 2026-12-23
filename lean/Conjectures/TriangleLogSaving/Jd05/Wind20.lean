import Conjectures.TriangleLogSaving.Jd05.Wind
namespace Extra
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma rootPass20 : ∀ z : Fin 12, rootTest (121 + z.val) = true := by decide +kernel
end Extra

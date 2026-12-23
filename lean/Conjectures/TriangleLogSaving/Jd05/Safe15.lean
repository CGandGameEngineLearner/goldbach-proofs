import Conjectures.TriangleLogSaving.Jd05.Screen
namespace Extra
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma safe15 : ∀ z : Fin 6, safeRow (21 + z.val) = true := by decide +kernel
end Extra

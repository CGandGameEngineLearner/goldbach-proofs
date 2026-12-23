import Conjectures.TriangleLogSaving.Jd05.Screen
namespace Extra
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma safe09 : ∀ z : Fin 1, safeRow (14 + z.val) = true := by decide +kernel
end Extra

import Conjectures.TriangleLogSaving.Jd05.Pair
namespace Extra
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma passRow11 : ∀ z : Fin 16, pairRow (99 + z.val) = true := by decide +kernel
end Extra

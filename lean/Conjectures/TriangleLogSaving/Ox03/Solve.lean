import Conjectures.TriangleLogSaving.Ox03.Count
import Conjectures.TriangleLogSaving.Ox03.Cases
namespace OX3
open Finset F
open scoped Classical
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma result : ((∀ H ∈ family, (modes (B ∪ H) 4).Nonempty ↔ 10 ≤ (quads (B ∪ H)).card) ∧
atTen.card = 3264 ∧ (atTen.filter fun H => (modes (B ∪ H) 4).card = 1).card = 136 ∧
(atTen.filter fun H => (modes (B ∪ H) 4).card = 3).card = 3128) := by
  apply tally
  intro k q hk hq
  exact oneCase hk hq
end OX3

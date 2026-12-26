import Mathlib
import Conjectures.TriangleLogSaving.Ol05.Cost
import Conjectures.TriangleLogSaving.Ol05.Cover
import Conjectures.TriangleLogSaving.Ol05.Totals

namespace F
open Finset
open scoped Classical
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
theorem result : pool.card = 165419 ∧ need.card = 1432 ∧ (need.filter fun a => a.1 = a.2.2.1).card = 1321 ∧
  (∀ a ∈ need, (B.filter fun V => hit V a).card = 1 ∧ cost a 7) ∧
  tally 1 = 82 ∧ tally 2 = 871 ∧ tally 3 = 220 ∧ tally 4 = 222 ∧ tally 5 = 1 ∧ tally 7 = 36 := by
  have h := costs (cost_iff Cert.complete)
  refine ⟨pool_card Cert.complete, need_card, need_three, ?_, h.2⟩
  intro a ha
  exact ⟨need_one a ha,h.1 a ha⟩
end F

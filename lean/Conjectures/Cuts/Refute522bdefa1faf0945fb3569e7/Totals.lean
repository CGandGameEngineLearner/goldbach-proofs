import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Inv

namespace KAO
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma totalOK : ∀ j ∈ I, (∑ i ∈ I, adj j i) = totals.getD j 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma vecOK : ∀ i ∈ I, vec i = (adj 171 i, adj 172 i, adj 173 i, adj 174 i, 0) := by decide +kernel

end KAO

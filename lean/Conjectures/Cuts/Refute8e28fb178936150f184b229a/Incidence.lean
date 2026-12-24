import Conjectures.Cuts.Refute8e28fb178936150f184b229a.Data

namespace KAO
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma rowOK : ∀ i ∈ I, r i ⊆ D ∧ (r i).card ≤ 26 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma ptsOK : ∀ x ∈ D, (I.filter fun i => x ∈ r i) = pts x := by decide +kernel

end KAO

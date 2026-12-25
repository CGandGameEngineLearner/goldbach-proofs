import Conjectures.TriangleLogSaving.Jg13.Data

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma rowOK : ∀ i ∈ I, r i ⊆ D := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma ptsOK : ∀ x ∈ D, (I.filter fun i => x ∈ r i) = pts x := by decide +kernel

end JG13K

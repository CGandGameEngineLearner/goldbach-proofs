import Conjectures.TriangleLogSaving.Jg13.Inv

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma denomPos : ∀ x ∈ D, (0 : ℤ) < denomAt x := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma totalOK : ∀ j ∈ I, (∑ i ∈ I, adj j i) = totals.getD j 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma vecOK : ∀ i ∈ I, vec i = (adj 171 i, adj 172 i, adj 173 i, adj 174 i, 0) := by decide +kernel

end JG13K

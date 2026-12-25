import Conjectures.TriangleLogSaving.Jg13.Groups

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root6 : ∀ i : Fin 1, goodRoot (6 + i.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root29 : ∀ i : Fin 35, goodRoot (131 + i.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root30 : ∀ i : Fin 9, goodRoot (166 + i.val) = true := by decide +kernel

end JG13K

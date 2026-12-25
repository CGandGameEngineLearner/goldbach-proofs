import Conjectures.TriangleLogSaving.Jg13.Groups

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root7 : ∀ i : Fin 1, goodRoot (7 + i.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root13 : ∀ i : Fin 1, goodRoot (13 + i.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root14 : ∀ i : Fin 1, goodRoot (14 + i.val) = true := by decide +kernel

end JG13K

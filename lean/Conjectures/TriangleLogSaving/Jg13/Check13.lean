import Conjectures.TriangleLogSaving.Jg13.Groups

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root17 : ∀ i : Fin 1, goodRoot (17 + i.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root21 : ∀ i : Fin 1, goodRoot (21 + i.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root24 : ∀ i : Fin 1, goodRoot (24 + i.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root28 : ∀ i : Fin 35, goodRoot (96 + i.val) = true := by decide +kernel

end JG13K

import Conjectures.TriangleLogSaving.Nx06.BothGroups
namespace XCut
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root25 : goodRoot 25 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root26 : goodRoot 26 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root27 : goodRoot 27 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma roots28 : ∀ i : Fin 68, goodRoot (28+i.val) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma roots96 : ∀ i : Fin 81, goodRoot (96+i.val) = true := by decide +kernel
end XCut

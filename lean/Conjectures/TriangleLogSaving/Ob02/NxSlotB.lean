import Conjectures.TriangleLogSaving.Ob02.NxData
namespace OBTwo
open Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma slot0 : ∀ i : Fin 28, ∀ x : Fin 171, (x.val ∈ L (i.val+12) ↔ slot (i.val+12) x.val) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma slot1 : ∀ i : Fin 28, ∀ x : Fin 171, (x.val ∈ L (i.val+40) ↔ slot (i.val+40) x.val) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma slot2 : ∀ i : Fin 28, ∀ x : Fin 171, (x.val ∈ L (i.val+68) ↔ slot (i.val+68) x.val) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma slot3 : ∀ i : Fin 28, ∀ x : Fin 171, (x.val ∈ L (i.val+96) ↔ slot (i.val+96) x.val) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma slot4 : ∀ i : Fin 28, ∀ x : Fin 171, (x.val ∈ L (i.val+124) ↔ slot (i.val+124) x.val) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma slot5 : ∀ i : Fin 23, ∀ x : Fin 171, (x.val ∈ L (i.val+152) ↔ slot (i.val+152) x.val) := by decide +kernel
end OBTwo

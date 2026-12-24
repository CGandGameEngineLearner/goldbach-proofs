import Conjectures.TriangleLogSaving.Nx05.NxGrid
namespace NXF
open Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma gb0 : ∀ i : Fin 4, ∀ j : Fin 175, i.val+4 < j.val → test (i.val+4) j.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma gb1 : ∀ i : Fin 4, ∀ j : Fin 175, i.val+8 < j.val → test (i.val+8) j.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma gb2 : ∀ i : Fin 4, ∀ j : Fin 175, i.val+12 < j.val → test (i.val+12) j.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma gb3 : ∀ i : Fin 4, ∀ j : Fin 175, i.val+16 < j.val → test (i.val+16) j.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma gb4 : ∀ i : Fin 4, ∀ j : Fin 175, i.val+20 < j.val → test (i.val+20) j.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma gb5 : ∀ i : Fin 4, ∀ j : Fin 175, i.val+24 < j.val → test (i.val+24) j.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma gb6 : ∀ i : Fin 24, ∀ j : Fin 175, i.val+28 < j.val → test (i.val+28) j.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma gb7 : ∀ i : Fin 30, ∀ j : Fin 175, i.val+52 < j.val → test (i.val+52) j.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma gb8 : ∀ i : Fin 42, ∀ j : Fin 175, i.val+82 < j.val → test (i.val+82) j.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma gb9 : ∀ i : Fin 51, ∀ j : Fin 175, i.val+124 < j.val → test (i.val+124) j.val := by decide +kernel
end NXF

import Conjectures.TriangleLogSaving.Kb06.Determinant

/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's JR06 (goldbach-proofs, 8be4850a7), in turn
based on JE02 and carl-joseph-lee's JE01. Check all retained
triples for the case with no active supplementary row. -/

namespace KB06
open Finset
-- Divide the unrestricted case by the first index so each kernel
-- reduction has a bounded live set of intermediate expressions.
def gate (i : ℕ) := !test 0 i || rootTest 0 i

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma gate_ok0 : ∀ z : Fin 5, gate (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma gate_ok1 : ∀ z : Fin 6, gate (5 + z.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma gate_ok2 : ∀ z : Fin 9, gate (11 + z.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma gate_ok3 : ∀ z : Fin 38, gate (20 + z.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma gate_ok4 : ∀ z : Fin 27, gate (58 + z.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma gate_ok5 : ∀ z : Fin 19, gate (85 + z.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma gate_ok6 : ∀ z : Fin 15, gate (104 + z.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma gate_ok7 : ∀ z : Fin 17, gate (119 + z.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma gate_ok8 : ∀ z : Fin 14, gate (136 + z.val) = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma gate_ok9 : ∀ z : Fin 25, gate (150 + z.val) = true := by decide +kernel

lemma gate_ok {i : ℕ} (hi : i < 175) : gate i = true := by
  by_cases h0 : i < 5
  · have h : gate (0 + (i - 0)) = true := gate_ok0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 11
  · have h : gate (5 + (i - 5)) = true := gate_ok1 ⟨i - 5, by omega⟩
    rwa [show 5 + (i - 5) = i by omega] at h
  by_cases h2 : i < 20
  · have h : gate (11 + (i - 11)) = true := gate_ok2 ⟨i - 11, by omega⟩
    rwa [show 11 + (i - 11) = i by omega] at h
  by_cases h3 : i < 58
  · have h : gate (20 + (i - 20)) = true := gate_ok3 ⟨i - 20, by omega⟩
    rwa [show 20 + (i - 20) = i by omega] at h
  by_cases h4 : i < 85
  · have h : gate (58 + (i - 58)) = true := gate_ok4 ⟨i - 58, by omega⟩
    rwa [show 58 + (i - 58) = i by omega] at h
  by_cases h5 : i < 104
  · have h : gate (85 + (i - 85)) = true := gate_ok5 ⟨i - 85, by omega⟩
    rwa [show 85 + (i - 85) = i by omega] at h
  by_cases h6 : i < 119
  · have h : gate (104 + (i - 104)) = true := gate_ok6 ⟨i - 104, by omega⟩
    rwa [show 104 + (i - 104) = i by omega] at h
  by_cases h7 : i < 136
  · have h : gate (119 + (i - 119)) = true := gate_ok7 ⟨i - 119, by omega⟩
    rwa [show 119 + (i - 119) = i by omega] at h
  by_cases h8 : i < 150
  · have h : gate (136 + (i - 136)) = true := gate_ok8 ⟨i - 136, by omega⟩
    rwa [show 136 + (i - 136) = i by omega] at h
  have h : gate (150 + (i - 150)) = true := gate_ok9 ⟨i - 150, by omega⟩
  rwa [show 150 + (i - 150) = i by omega] at h

lemma unrestricted : passes 0 := by
  refine List.all_eq_true.mpr fun i hi => ?_
  obtain ⟨hi,he⟩ := List.mem_filter.mp hi
  have h := gate_ok (List.mem_range.mp hi)
  simpa [gate,he] using h

end KB06

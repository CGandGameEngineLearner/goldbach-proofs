import Conjectures.TriangleLogSaving.Pa05.OV.Incidence
import Mathlib.Algebra.BigOperators.Ring.Finset

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

namespace Balance

/- The eight regions come in four complementary pairs P and N.
Give one unit to each member of a pair when both occur. In addition,
give one unit to each of the four P regions when all four occur,
and independently do the same for the four N regions. This makes
the mass difference identical in all pairs. -/

def crossesAt (i : ℕ) : Prop :=
  ∀ j ∈ nbr i, j ∈ I ∧ (∃ x ∈ r i, x ∈ r j) ∧
    (∃ x ∈ r i, x ∉ r j) ∧ (∃ x ∈ r j, x ∉ r i)
instance (i : ℕ) : Decidable (crossesAt i) := by unfold crossesAt; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma seen0 : ∀ q : Fin 5, crossesAt (0+q.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma seen5 : ∀ q : Fin 4, crossesAt (5+q.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma seen9 : ∀ q : Fin 5, crossesAt (9+q.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma seen14 : ∀ q : Fin 6, crossesAt (14+q.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma seen20 : ∀ q : Fin 8, crossesAt (20+q.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma seen28 : ∀ q : Fin 52, crossesAt (28+q.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma seen80 : ∀ q : Fin 101, crossesAt (80+q.val) := by decide +kernel

lemma crosses : ∀ i ∈ I, ∀ j ∈ nbr i, j ∈ I ∧
    (∃ x ∈ r i, x ∈ r j) ∧ (∃ x ∈ r i, x ∉ r j) ∧ (∃ x ∈ r j, x ∉ r i) := by
  intro i hi
  have lt : i < 181 := mem_range.mp hi
  by_cases h0 : i < 5
  · have z := seen0 ⟨i-0,by omega⟩
    change crossesAt (0+(i-0)) at z
    rw [show 0+(i-0) = i by omega] at z
    exact z
  by_cases h5 : i < 9
  · have z := seen5 ⟨i-5,by omega⟩
    change crossesAt (5+(i-5)) at z
    rw [show 5+(i-5) = i by omega] at z
    exact z
  by_cases h9 : i < 14
  · have z := seen9 ⟨i-9,by omega⟩
    change crossesAt (9+(i-9)) at z
    rw [show 9+(i-9) = i by omega] at z
    exact z
  by_cases h14 : i < 20
  · have z := seen14 ⟨i-14,by omega⟩
    change crossesAt (14+(i-14)) at z
    rw [show 14+(i-14) = i by omega] at z
    exact z
  by_cases h20 : i < 28
  · have z := seen20 ⟨i-20,by omega⟩
    change crossesAt (20+(i-20)) at z
    rw [show 20+(i-20) = i by omega] at z
    exact z
  by_cases h28 : i < 80
  · have z := seen28 ⟨i-28,by omega⟩
    change crossesAt (28+(i-28)) at z
    rw [show 28+(i-28) = i by omega] at z
    exact z
  by_cases h80 : i < 181
  · have z := seen80 ⟨i-80,by omega⟩
    change crossesAt (80+(i-80)) at z
    rw [show 80+(i-80) = i by omega] at z
    exact z
  omega

end Balance
end XFour

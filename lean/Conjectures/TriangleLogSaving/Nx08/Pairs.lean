import Conjectures.TriangleLogSaving.Nx08.Rank

/- SPDX-License-Identifier: Apache-2.0
The first two relations were chosen so all vanishing two-by-two minors
belong to pairs of disjoint rows. Each such pair misses a point as well. -/
namespace NX08Cert
open Finset

def Compatible (i j : ℕ) : Prop :=
  vec i 0 * vec j 1 ≠ vec i 1 * vec j 0 ∨
    (Disjoint (r i) (r j) ∧ ∃ x ∈ D, x ∉ r i ∧ x ∉ r j)

instance (i j : ℕ) : Decidable (Compatible i j) := by
  unfold Compatible
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma pair0 : ∀ k : Fin 25, ∀ j : Fin 175,
    0 + k.val ≠ j.val → Compatible (0 + k.val) j.val := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma pair25 : ∀ k : Fin 25, ∀ j : Fin 175,
    25 + k.val ≠ j.val → Compatible (25 + k.val) j.val := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma pair50 : ∀ k : Fin 25, ∀ j : Fin 175,
    50 + k.val ≠ j.val → Compatible (50 + k.val) j.val := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma pair75 : ∀ k : Fin 25, ∀ j : Fin 175,
    75 + k.val ≠ j.val → Compatible (75 + k.val) j.val := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma pair100 : ∀ k : Fin 25, ∀ j : Fin 175,
    100 + k.val ≠ j.val → Compatible (100 + k.val) j.val := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma pair125 : ∀ k : Fin 25, ∀ j : Fin 175,
    125 + k.val ≠ j.val → Compatible (125 + k.val) j.val := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma pair150 : ∀ k : Fin 25, ∀ j : Fin 175,
    150 + k.val ≠ j.val → Compatible (150 + k.val) j.val := by decide +kernel

lemma pair_check (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    Compatible i j := by
  have li : i < 175 := mem_range.mp hi
  have lj : j < 175 := mem_range.mp hj
  by_cases h0 : i < 25
  · have eq : 0 + (i - 0) = i := by omega
    have hh : 0 + (i - 0) ≠ j → Compatible (0 + (i - 0)) j :=
      pair0 ⟨i - 0, by omega⟩ ⟨j, lj⟩
    rw [eq] at hh
    exact hh hne
  by_cases h25 : i < 50
  · have eq : 25 + (i - 25) = i := by omega
    have hh : 25 + (i - 25) ≠ j → Compatible (25 + (i - 25)) j :=
      pair25 ⟨i - 25, by omega⟩ ⟨j, lj⟩
    rw [eq] at hh
    exact hh hne
  by_cases h50 : i < 75
  · have eq : 50 + (i - 50) = i := by omega
    have hh : 50 + (i - 50) ≠ j → Compatible (50 + (i - 50)) j :=
      pair50 ⟨i - 50, by omega⟩ ⟨j, lj⟩
    rw [eq] at hh
    exact hh hne
  by_cases h75 : i < 100
  · have eq : 75 + (i - 75) = i := by omega
    have hh : 75 + (i - 75) ≠ j → Compatible (75 + (i - 75)) j :=
      pair75 ⟨i - 75, by omega⟩ ⟨j, lj⟩
    rw [eq] at hh
    exact hh hne
  by_cases h100 : i < 125
  · have eq : 100 + (i - 100) = i := by omega
    have hh : 100 + (i - 100) ≠ j → Compatible (100 + (i - 100)) j :=
      pair100 ⟨i - 100, by omega⟩ ⟨j, lj⟩
    rw [eq] at hh
    exact hh hne
  by_cases h125 : i < 150
  · have eq : 125 + (i - 125) = i := by omega
    have hh : 125 + (i - 125) ≠ j → Compatible (125 + (i - 125)) j :=
      pair125 ⟨i - 125, by omega⟩ ⟨j, lj⟩
    rw [eq] at hh
    exact hh hne
  by_cases h150 : i < 175
  · have eq : 150 + (i - 150) = i := by omega
    have hh : 150 + (i - 150) ≠ j → Compatible (150 + (i - 150)) j :=
      pair150 ⟨i - 150, by omega⟩ ⟨j, lj⟩
    rw [eq] at hh
    exact hh hne
  omega

end NX08Cert

import Conjectures.TriangleLogSaving.Ks02.Net
namespace KSD
open Finset KAO

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEdge0 : ∀ t : Fin 4, ∀ j ∈ U, (0 + t.val) < j → j ∈ nb (0 + t.val) ∨ Disjoint (r (0 + t.val)) (r j) ∨ r (0 + t.val) ⊆ r j ∨ r j ⊆ r (0 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEdge1 : ∀ t : Fin 4, ∀ j ∈ U, (4 + t.val) < j → j ∈ nb (4 + t.val) ∨ Disjoint (r (4 + t.val)) (r j) ∨ r (4 + t.val) ⊆ r j ∨ r j ⊆ r (4 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEdge2 : ∀ t : Fin 4, ∀ j ∈ U, (8 + t.val) < j → j ∈ nb (8 + t.val) ∨ Disjoint (r (8 + t.val)) (r j) ∨ r (8 + t.val) ⊆ r j ∨ r j ⊆ r (8 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEdge3 : ∀ t : Fin 4, ∀ j ∈ U, (12 + t.val) < j → j ∈ nb (12 + t.val) ∨ Disjoint (r (12 + t.val)) (r j) ∨ r (12 + t.val) ⊆ r j ∨ r j ⊆ r (12 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEdge4 : ∀ t : Fin 4, ∀ j ∈ U, (16 + t.val) < j → j ∈ nb (16 + t.val) ∨ Disjoint (r (16 + t.val)) (r j) ∨ r (16 + t.val) ⊆ r j ∨ r j ⊆ r (16 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEdge5 : ∀ t : Fin 4, ∀ j ∈ U, (20 + t.val) < j → j ∈ nb (20 + t.val) ∨ Disjoint (r (20 + t.val)) (r j) ∨ r (20 + t.val) ⊆ r j ∨ r j ⊆ r (20 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEdge6 : ∀ t : Fin 4, ∀ j ∈ U, (24 + t.val) < j → j ∈ nb (24 + t.val) ∨ Disjoint (r (24 + t.val)) (r j) ∨ r (24 + t.val) ⊆ r j ∨ r j ⊆ r (24 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEdge7 : ∀ t : Fin 22, ∀ j ∈ U, (28 + t.val) < j → j ∈ nb (28 + t.val) ∨ Disjoint (r (28 + t.val)) (r j) ∨ r (28 + t.val) ⊆ r j ∨ r j ⊆ r (28 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEdge8 : ∀ t : Fin 25, ∀ j ∈ U, (50 + t.val) < j → j ∈ nb (50 + t.val) ∨ Disjoint (r (50 + t.val)) (r j) ∨ r (50 + t.val) ⊆ r j ∨ r j ⊆ r (50 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEdge9 : ∀ t : Fin 25, ∀ j ∈ U, (75 + t.val) < j → j ∈ nb (75 + t.val) ∨ Disjoint (r (75 + t.val)) (r j) ∨ r (75 + t.val) ⊆ r j ∨ r j ⊆ r (75 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEdge10 : ∀ t : Fin 35, ∀ j ∈ U, (100 + t.val) < j → j ∈ nb (100 + t.val) ∨ Disjoint (r (100 + t.val)) (r j) ∨ r (100 + t.val) ⊆ r j ∨ r j ⊆ r (100 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEdge11 : ∀ t : Fin 40, ∀ j ∈ U, (135 + t.val) < j → j ∈ nb (135 + t.val) ∨ Disjoint (r (135 + t.val)) (r j) ∨ r (135 + t.val) ⊆ r j ∨ r j ⊆ r (135 + t.val) := by decide +kernel

lemma allEdge : ∀ i ∈ U, ∀ j ∈ U, i < j → j ∈ nb i ∨ Disjoint (r i) (r j) ∨ r i ⊆ r j ∨ r j ⊆ r i := by
  intro i hi
  obtain ⟨hi0,hi1⟩ := mem_erase.mp hi
  have h175 := mem_range.mp hi1
  by_cases h0 : i < 4
  · have h : ∀ j ∈ U, (0 + (i - 0)) < j → j ∈ nb (0 + (i - 0)) ∨ Disjoint (r (0 + (i - 0))) (r j) ∨ r (0 + (i - 0)) ⊆ r j ∨ r j ⊆ r (0 + (i - 0)) := okEdge0 ⟨i - 0, by omega⟩
    rw [show 0 + (i - 0) = i by omega] at h
    exact h
  by_cases h1 : i < 8
  · have h : ∀ j ∈ U, (4 + (i - 4)) < j → j ∈ nb (4 + (i - 4)) ∨ Disjoint (r (4 + (i - 4))) (r j) ∨ r (4 + (i - 4)) ⊆ r j ∨ r j ⊆ r (4 + (i - 4)) := okEdge1 ⟨i - 4, by omega⟩
    rw [show 4 + (i - 4) = i by omega] at h
    exact h
  by_cases h2 : i < 12
  · have h : ∀ j ∈ U, (8 + (i - 8)) < j → j ∈ nb (8 + (i - 8)) ∨ Disjoint (r (8 + (i - 8))) (r j) ∨ r (8 + (i - 8)) ⊆ r j ∨ r j ⊆ r (8 + (i - 8)) := okEdge2 ⟨i - 8, by omega⟩
    rw [show 8 + (i - 8) = i by omega] at h
    exact h
  by_cases h3 : i < 16
  · have h : ∀ j ∈ U, (12 + (i - 12)) < j → j ∈ nb (12 + (i - 12)) ∨ Disjoint (r (12 + (i - 12))) (r j) ∨ r (12 + (i - 12)) ⊆ r j ∨ r j ⊆ r (12 + (i - 12)) := okEdge3 ⟨i - 12, by omega⟩
    rw [show 12 + (i - 12) = i by omega] at h
    exact h
  by_cases h4 : i < 20
  · have h : ∀ j ∈ U, (16 + (i - 16)) < j → j ∈ nb (16 + (i - 16)) ∨ Disjoint (r (16 + (i - 16))) (r j) ∨ r (16 + (i - 16)) ⊆ r j ∨ r j ⊆ r (16 + (i - 16)) := okEdge4 ⟨i - 16, by omega⟩
    rw [show 16 + (i - 16) = i by omega] at h
    exact h
  by_cases h5 : i < 24
  · have h : ∀ j ∈ U, (20 + (i - 20)) < j → j ∈ nb (20 + (i - 20)) ∨ Disjoint (r (20 + (i - 20))) (r j) ∨ r (20 + (i - 20)) ⊆ r j ∨ r j ⊆ r (20 + (i - 20)) := okEdge5 ⟨i - 20, by omega⟩
    rw [show 20 + (i - 20) = i by omega] at h
    exact h
  by_cases h6 : i < 28
  · have h : ∀ j ∈ U, (24 + (i - 24)) < j → j ∈ nb (24 + (i - 24)) ∨ Disjoint (r (24 + (i - 24))) (r j) ∨ r (24 + (i - 24)) ⊆ r j ∨ r j ⊆ r (24 + (i - 24)) := okEdge6 ⟨i - 24, by omega⟩
    rw [show 24 + (i - 24) = i by omega] at h
    exact h
  by_cases h7 : i < 50
  · have h : ∀ j ∈ U, (28 + (i - 28)) < j → j ∈ nb (28 + (i - 28)) ∨ Disjoint (r (28 + (i - 28))) (r j) ∨ r (28 + (i - 28)) ⊆ r j ∨ r j ⊆ r (28 + (i - 28)) := okEdge7 ⟨i - 28, by omega⟩
    rw [show 28 + (i - 28) = i by omega] at h
    exact h
  by_cases h8 : i < 75
  · have h : ∀ j ∈ U, (50 + (i - 50)) < j → j ∈ nb (50 + (i - 50)) ∨ Disjoint (r (50 + (i - 50))) (r j) ∨ r (50 + (i - 50)) ⊆ r j ∨ r j ⊆ r (50 + (i - 50)) := okEdge8 ⟨i - 50, by omega⟩
    rw [show 50 + (i - 50) = i by omega] at h
    exact h
  by_cases h9 : i < 100
  · have h : ∀ j ∈ U, (75 + (i - 75)) < j → j ∈ nb (75 + (i - 75)) ∨ Disjoint (r (75 + (i - 75))) (r j) ∨ r (75 + (i - 75)) ⊆ r j ∨ r j ⊆ r (75 + (i - 75)) := okEdge9 ⟨i - 75, by omega⟩
    rw [show 75 + (i - 75) = i by omega] at h
    exact h
  by_cases h10 : i < 135
  · have h : ∀ j ∈ U, (100 + (i - 100)) < j → j ∈ nb (100 + (i - 100)) ∨ Disjoint (r (100 + (i - 100))) (r j) ∨ r (100 + (i - 100)) ⊆ r j ∨ r j ⊆ r (100 + (i - 100)) := okEdge10 ⟨i - 100, by omega⟩
    rw [show 100 + (i - 100) = i by omega] at h
    exact h
  by_cases h11 : i < 175
  · have h : ∀ j ∈ U, (135 + (i - 135)) < j → j ∈ nb (135 + (i - 135)) ∨ Disjoint (r (135 + (i - 135))) (r j) ∨ r (135 + (i - 135)) ⊆ r j ∨ r j ⊆ r (135 + (i - 135)) := okEdge11 ⟨i - 135, by omega⟩
    rw [show 135 + (i - 135) = i by omega] at h
    exact h
  omega
end KSD

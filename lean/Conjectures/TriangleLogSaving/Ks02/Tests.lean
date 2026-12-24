import Conjectures.TriangleLogSaving.Ks02.Net
namespace KSD
open Finset KAO

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests0 : ∀ t : Fin 2, (0 + t.val) ≠ 85 → root (0 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests1 : ∀ t : Fin 2, (2 + t.val) ≠ 85 → root (2 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests2 : ∀ t : Fin 2, (4 + t.val) ≠ 85 → root (4 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests3 : ∀ t : Fin 2, (6 + t.val) ≠ 85 → root (6 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests4 : ∀ t : Fin 2, (8 + t.val) ≠ 85 → root (8 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests5 : ∀ t : Fin 2, (10 + t.val) ≠ 85 → root (10 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests6 : ∀ t : Fin 2, (12 + t.val) ≠ 85 → root (12 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests7 : ∀ t : Fin 2, (14 + t.val) ≠ 85 → root (14 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests8 : ∀ t : Fin 2, (16 + t.val) ≠ 85 → root (16 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests9 : ∀ t : Fin 2, (18 + t.val) ≠ 85 → root (18 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests10 : ∀ t : Fin 2, (20 + t.val) ≠ 85 → root (20 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests11 : ∀ t : Fin 2, (22 + t.val) ≠ 85 → root (22 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests12 : ∀ t : Fin 2, (24 + t.val) ≠ 85 → root (24 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests13 : ∀ t : Fin 2, (26 + t.val) ≠ 85 → root (26 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests14 : ∀ t : Fin 12, (28 + t.val) ≠ 85 → root (28 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests15 : ∀ t : Fin 25, (40 + t.val) ≠ 85 → root (40 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests16 : ∀ t : Fin 35, (65 + t.val) ≠ 85 → root (65 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests17 : ∀ t : Fin 35, (100 + t.val) ≠ 85 → root (100 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okTests18 : ∀ t : Fin 40, (135 + t.val) ≠ 85 → root (135 + t.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000000 in
lemma okEmpty : valid [] = true := by decide +kernel

lemma allTests : ∀ i ∈ U, root i = true := by
  intro i hi
  obtain ⟨hi0,hi1⟩ := mem_erase.mp hi
  have h175 := mem_range.mp hi1
  by_cases h0 : i < 2
  · have h : (0 + (i - 0)) ≠ 85 → root (0 + (i - 0)) = true := okTests0 ⟨i - 0, by omega⟩
    rw [show 0 + (i - 0) = i by omega] at h
    exact h hi0
  by_cases h1 : i < 4
  · have h : (2 + (i - 2)) ≠ 85 → root (2 + (i - 2)) = true := okTests1 ⟨i - 2, by omega⟩
    rw [show 2 + (i - 2) = i by omega] at h
    exact h hi0
  by_cases h2 : i < 6
  · have h : (4 + (i - 4)) ≠ 85 → root (4 + (i - 4)) = true := okTests2 ⟨i - 4, by omega⟩
    rw [show 4 + (i - 4) = i by omega] at h
    exact h hi0
  by_cases h3 : i < 8
  · have h : (6 + (i - 6)) ≠ 85 → root (6 + (i - 6)) = true := okTests3 ⟨i - 6, by omega⟩
    rw [show 6 + (i - 6) = i by omega] at h
    exact h hi0
  by_cases h4 : i < 10
  · have h : (8 + (i - 8)) ≠ 85 → root (8 + (i - 8)) = true := okTests4 ⟨i - 8, by omega⟩
    rw [show 8 + (i - 8) = i by omega] at h
    exact h hi0
  by_cases h5 : i < 12
  · have h : (10 + (i - 10)) ≠ 85 → root (10 + (i - 10)) = true := okTests5 ⟨i - 10, by omega⟩
    rw [show 10 + (i - 10) = i by omega] at h
    exact h hi0
  by_cases h6 : i < 14
  · have h : (12 + (i - 12)) ≠ 85 → root (12 + (i - 12)) = true := okTests6 ⟨i - 12, by omega⟩
    rw [show 12 + (i - 12) = i by omega] at h
    exact h hi0
  by_cases h7 : i < 16
  · have h : (14 + (i - 14)) ≠ 85 → root (14 + (i - 14)) = true := okTests7 ⟨i - 14, by omega⟩
    rw [show 14 + (i - 14) = i by omega] at h
    exact h hi0
  by_cases h8 : i < 18
  · have h : (16 + (i - 16)) ≠ 85 → root (16 + (i - 16)) = true := okTests8 ⟨i - 16, by omega⟩
    rw [show 16 + (i - 16) = i by omega] at h
    exact h hi0
  by_cases h9 : i < 20
  · have h : (18 + (i - 18)) ≠ 85 → root (18 + (i - 18)) = true := okTests9 ⟨i - 18, by omega⟩
    rw [show 18 + (i - 18) = i by omega] at h
    exact h hi0
  by_cases h10 : i < 22
  · have h : (20 + (i - 20)) ≠ 85 → root (20 + (i - 20)) = true := okTests10 ⟨i - 20, by omega⟩
    rw [show 20 + (i - 20) = i by omega] at h
    exact h hi0
  by_cases h11 : i < 24
  · have h : (22 + (i - 22)) ≠ 85 → root (22 + (i - 22)) = true := okTests11 ⟨i - 22, by omega⟩
    rw [show 22 + (i - 22) = i by omega] at h
    exact h hi0
  by_cases h12 : i < 26
  · have h : (24 + (i - 24)) ≠ 85 → root (24 + (i - 24)) = true := okTests12 ⟨i - 24, by omega⟩
    rw [show 24 + (i - 24) = i by omega] at h
    exact h hi0
  by_cases h13 : i < 28
  · have h : (26 + (i - 26)) ≠ 85 → root (26 + (i - 26)) = true := okTests13 ⟨i - 26, by omega⟩
    rw [show 26 + (i - 26) = i by omega] at h
    exact h hi0
  by_cases h14 : i < 40
  · have h : (28 + (i - 28)) ≠ 85 → root (28 + (i - 28)) = true := okTests14 ⟨i - 28, by omega⟩
    rw [show 28 + (i - 28) = i by omega] at h
    exact h hi0
  by_cases h15 : i < 65
  · have h : (40 + (i - 40)) ≠ 85 → root (40 + (i - 40)) = true := okTests15 ⟨i - 40, by omega⟩
    rw [show 40 + (i - 40) = i by omega] at h
    exact h hi0
  by_cases h16 : i < 100
  · have h : (65 + (i - 65)) ≠ 85 → root (65 + (i - 65)) = true := okTests16 ⟨i - 65, by omega⟩
    rw [show 65 + (i - 65) = i by omega] at h
    exact h hi0
  by_cases h17 : i < 135
  · have h : (100 + (i - 100)) ≠ 85 → root (100 + (i - 100)) = true := okTests17 ⟨i - 100, by omega⟩
    rw [show 100 + (i - 100) = i by omega] at h
    exact h hi0
  by_cases h18 : i < 175
  · have h : (135 + (i - 135)) ≠ 85 → root (135 + (i - 135)) = true := okTests18 ⟨i - 135, by omega⟩
    rw [show 135 + (i - 135) = i by omega] at h
    exact h hi0
  omega
end KSD

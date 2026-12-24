import Conjectures.TriangleLogSaving.Ks01.Data

namespace KAO
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma tapeOK0 : ∀ t : Fin 25, (if (0 + t.val)=175 then ({154} : Finset ℕ) else b (0 + t.val)) = r (0 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma tapeOK1 : ∀ t : Fin 25, (if (25 + t.val)=175 then ({154} : Finset ℕ) else b (25 + t.val)) = r (25 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma tapeOK2 : ∀ t : Fin 25, (if (50 + t.val)=175 then ({154} : Finset ℕ) else b (50 + t.val)) = r (50 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma tapeOK3 : ∀ t : Fin 25, (if (75 + t.val)=175 then ({154} : Finset ℕ) else b (75 + t.val)) = r (75 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma tapeOK4 : ∀ t : Fin 25, (if (100 + t.val)=175 then ({154} : Finset ℕ) else b (100 + t.val)) = r (100 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma tapeOK5 : ∀ t : Fin 25, (if (125 + t.val)=175 then ({154} : Finset ℕ) else b (125 + t.val)) = r (125 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma tapeOK6 : ∀ t : Fin 25, (if (150 + t.val)=175 then ({154} : Finset ℕ) else b (150 + t.val)) = r (150 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma tapeOK7 : ∀ t : Fin 1, (if (175 + t.val)=175 then ({154} : Finset ℕ) else b (175 + t.val)) = r (175 + t.val) := by decide +kernel

lemma tapeOK : ∀ i ∈ I, (if i=175 then ({154} : Finset ℕ) else b i) = r i := by
  intro i hi
  have hh : i < 176 := mem_range.mp hi
  by_cases h0 : i < 25
  · have h : (if (0 + (i - 0))=175 then ({154} : Finset ℕ) else b (0 + (i - 0))) = r (0 + (i - 0)) := tapeOK0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 50
  · have h : (if (25 + (i - 25))=175 then ({154} : Finset ℕ) else b (25 + (i - 25))) = r (25 + (i - 25)) := tapeOK1 ⟨i - 25, by omega⟩
    rwa [show 25 + (i - 25) = i by omega] at h
  by_cases h2 : i < 75
  · have h : (if (50 + (i - 50))=175 then ({154} : Finset ℕ) else b (50 + (i - 50))) = r (50 + (i - 50)) := tapeOK2 ⟨i - 50, by omega⟩
    rwa [show 50 + (i - 50) = i by omega] at h
  by_cases h3 : i < 100
  · have h : (if (75 + (i - 75))=175 then ({154} : Finset ℕ) else b (75 + (i - 75))) = r (75 + (i - 75)) := tapeOK3 ⟨i - 75, by omega⟩
    rwa [show 75 + (i - 75) = i by omega] at h
  by_cases h4 : i < 125
  · have h : (if (100 + (i - 100))=175 then ({154} : Finset ℕ) else b (100 + (i - 100))) = r (100 + (i - 100)) := tapeOK4 ⟨i - 100, by omega⟩
    rwa [show 100 + (i - 100) = i by omega] at h
  by_cases h5 : i < 150
  · have h : (if (125 + (i - 125))=175 then ({154} : Finset ℕ) else b (125 + (i - 125))) = r (125 + (i - 125)) := tapeOK5 ⟨i - 125, by omega⟩
    rwa [show 125 + (i - 125) = i by omega] at h
  by_cases h6 : i < 175
  · have h : (if (150 + (i - 150))=175 then ({154} : Finset ℕ) else b (150 + (i - 150))) = r (150 + (i - 150)) := tapeOK6 ⟨i - 150, by omega⟩
    rwa [show 150 + (i - 150) = i by omega] at h
  by_cases h7 : i < 176
  · have h : (if (175 + (i - 175))=175 then ({154} : Finset ℕ) else b (175 + (i - 175))) = r (175 + (i - 175)) := tapeOK7 ⟨i - 175, by omega⟩
    rwa [show 175 + (i - 175) = i by omega] at h
  omega

end KAO

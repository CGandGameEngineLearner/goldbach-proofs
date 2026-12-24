import Conjectures.TriangleLogSaving.Ks04.Inv

namespace KAO
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK0 : ∀ t : Fin 25, ∀ x : Fin 171, certCol (0 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK1 : ∀ t : Fin 25, ∀ x : Fin 171, certCol (25 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK2 : ∀ t : Fin 25, ∀ x : Fin 171, certCol (50 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK3 : ∀ t : Fin 25, ∀ x : Fin 171, certCol (75 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK4 : ∀ t : Fin 25, ∀ x : Fin 171, certCol (100 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK5 : ∀ t : Fin 25, ∀ x : Fin 171, certCol (125 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK6 : ∀ t : Fin 25, ∀ x : Fin 171, certCol (150 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK7 : ∀ t : Fin 1, ∀ x : Fin 171, certCol (175 + t.val) x.val := by decide +kernel

lemma colOK : ∀ i ∈ I, ∀ x : Fin 171, certCol i x.val := by
  intro i hi
  have hh : i < 176 := mem_range.mp hi
  by_cases h0 : i < 25
  · have h : ∀ x : Fin 171, certCol (0 + (i - 0)) x.val := colOK0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 50
  · have h : ∀ x : Fin 171, certCol (25 + (i - 25)) x.val := colOK1 ⟨i - 25, by omega⟩
    rwa [show 25 + (i - 25) = i by omega] at h
  by_cases h2 : i < 75
  · have h : ∀ x : Fin 171, certCol (50 + (i - 50)) x.val := colOK2 ⟨i - 50, by omega⟩
    rwa [show 50 + (i - 50) = i by omega] at h
  by_cases h3 : i < 100
  · have h : ∀ x : Fin 171, certCol (75 + (i - 75)) x.val := colOK3 ⟨i - 75, by omega⟩
    rwa [show 75 + (i - 75) = i by omega] at h
  by_cases h4 : i < 125
  · have h : ∀ x : Fin 171, certCol (100 + (i - 100)) x.val := colOK4 ⟨i - 100, by omega⟩
    rwa [show 100 + (i - 100) = i by omega] at h
  by_cases h5 : i < 150
  · have h : ∀ x : Fin 171, certCol (125 + (i - 125)) x.val := colOK5 ⟨i - 125, by omega⟩
    rwa [show 125 + (i - 125) = i by omega] at h
  by_cases h6 : i < 175
  · have h : ∀ x : Fin 171, certCol (150 + (i - 150)) x.val := colOK6 ⟨i - 150, by omega⟩
    rwa [show 150 + (i - 150) = i by omega] at h
  by_cases h7 : i < 176
  · have h : ∀ x : Fin 171, certCol (175 + (i - 175)) x.val := colOK7 ⟨i - 175, by omega⟩
    rwa [show 175 + (i - 175) = i by omega] at h
  omega

end KAO

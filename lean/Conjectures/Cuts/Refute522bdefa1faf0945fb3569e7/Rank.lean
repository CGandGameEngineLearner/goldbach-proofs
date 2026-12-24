import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Inv

namespace KAO
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK0 : ∀ t : Fin 23, ∀ x : Fin 171, certCol (0 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK1 : ∀ t : Fin 23, ∀ x : Fin 171, certCol (23 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK2 : ∀ t : Fin 23, ∀ x : Fin 171, certCol (46 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK3 : ∀ t : Fin 23, ∀ x : Fin 171, certCol (69 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK4 : ∀ t : Fin 23, ∀ x : Fin 171, certCol (92 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK5 : ∀ t : Fin 23, ∀ x : Fin 171, certCol (115 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK6 : ∀ t : Fin 23, ∀ x : Fin 171, certCol (138 + t.val) x.val := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma colOK7 : ∀ t : Fin 17, ∀ x : Fin 171, certCol (161 + t.val) x.val := by decide +kernel

lemma colOK : ∀ i ∈ I, ∀ x : Fin 171, certCol i x.val := by
  intro i hi
  have hh : i < 178 := mem_range.mp hi
  by_cases h0 : i < 23
  · have h : ∀ x : Fin 171, certCol (0 + (i - 0)) x.val := colOK0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 46
  · have h : ∀ x : Fin 171, certCol (23 + (i - 23)) x.val := colOK1 ⟨i - 23, by omega⟩
    rwa [show 23 + (i - 23) = i by omega] at h
  by_cases h2 : i < 69
  · have h : ∀ x : Fin 171, certCol (46 + (i - 46)) x.val := colOK2 ⟨i - 46, by omega⟩
    rwa [show 46 + (i - 46) = i by omega] at h
  by_cases h3 : i < 92
  · have h : ∀ x : Fin 171, certCol (69 + (i - 69)) x.val := colOK3 ⟨i - 69, by omega⟩
    rwa [show 69 + (i - 69) = i by omega] at h
  by_cases h4 : i < 115
  · have h : ∀ x : Fin 171, certCol (92 + (i - 92)) x.val := colOK4 ⟨i - 92, by omega⟩
    rwa [show 92 + (i - 92) = i by omega] at h
  by_cases h5 : i < 138
  · have h : ∀ x : Fin 171, certCol (115 + (i - 115)) x.val := colOK5 ⟨i - 115, by omega⟩
    rwa [show 115 + (i - 115) = i by omega] at h
  by_cases h6 : i < 161
  · have h : ∀ x : Fin 171, certCol (138 + (i - 138)) x.val := colOK6 ⟨i - 138, by omega⟩
    rwa [show 138 + (i - 138) = i by omega] at h
  by_cases h7 : i < 178
  · have h : ∀ x : Fin 171, certCol (161 + (i - 161)) x.val := colOK7 ⟨i - 161, by omega⟩
    rwa [show 161 + (i - 161) = i by omega] at h
  omega

end KAO

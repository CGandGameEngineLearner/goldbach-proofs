import Conjectures.Cuts.Refute8e28fb178936150f184b229a.Data

namespace KAO
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma minorOK0 : ∀ t : Fin 3, check 3 (0 + t.val) [] (nbr (0 + t.val)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma minorOK1 : ∀ t : Fin 3, check 3 (3 + t.val) [] (nbr (3 + t.val)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma minorOK2 : ∀ t : Fin 3, check 3 (6 + t.val) [] (nbr (6 + t.val)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma minorOK3 : ∀ t : Fin 3, check 3 (9 + t.val) [] (nbr (9 + t.val)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma minorOK4 : ∀ t : Fin 3, check 3 (12 + t.val) [] (nbr (12 + t.val)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma minorOK5 : ∀ t : Fin 3, check 3 (15 + t.val) [] (nbr (15 + t.val)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma minorOK6 : ∀ t : Fin 4, check 3 (18 + t.val) [] (nbr (18 + t.val)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma minorOK7 : ∀ t : Fin 6, check 3 (22 + t.val) [] (nbr (22 + t.val)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma minorOK8 : ∀ t : Fin 37, check 3 (28 + t.val) [] (nbr (28 + t.val)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma minorOK9 : ∀ t : Fin 45, check 3 (65 + t.val) [] (nbr (65 + t.val)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma minorOK10 : ∀ t : Fin 65, check 3 (110 + t.val) [] (nbr (110 + t.val)) = true := by decide +kernel

lemma minorOK : ∀ i ∈ I, check 3 i [] (nbr i) = true := by
  intro i hi
  have hh : i < 175 := mem_range.mp hi
  by_cases h0 : i < 3
  · have h : check 3 (0 + (i - 0)) [] (nbr (0 + (i - 0))) = true := minorOK0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 6
  · have h : check 3 (3 + (i - 3)) [] (nbr (3 + (i - 3))) = true := minorOK1 ⟨i - 3, by omega⟩
    rwa [show 3 + (i - 3) = i by omega] at h
  by_cases h2 : i < 9
  · have h : check 3 (6 + (i - 6)) [] (nbr (6 + (i - 6))) = true := minorOK2 ⟨i - 6, by omega⟩
    rwa [show 6 + (i - 6) = i by omega] at h
  by_cases h3 : i < 12
  · have h : check 3 (9 + (i - 9)) [] (nbr (9 + (i - 9))) = true := minorOK3 ⟨i - 9, by omega⟩
    rwa [show 9 + (i - 9) = i by omega] at h
  by_cases h4 : i < 15
  · have h : check 3 (12 + (i - 12)) [] (nbr (12 + (i - 12))) = true := minorOK4 ⟨i - 12, by omega⟩
    rwa [show 12 + (i - 12) = i by omega] at h
  by_cases h5 : i < 18
  · have h : check 3 (15 + (i - 15)) [] (nbr (15 + (i - 15))) = true := minorOK5 ⟨i - 15, by omega⟩
    rwa [show 15 + (i - 15) = i by omega] at h
  by_cases h6 : i < 22
  · have h : check 3 (18 + (i - 18)) [] (nbr (18 + (i - 18))) = true := minorOK6 ⟨i - 18, by omega⟩
    rwa [show 18 + (i - 18) = i by omega] at h
  by_cases h7 : i < 28
  · have h : check 3 (22 + (i - 22)) [] (nbr (22 + (i - 22))) = true := minorOK7 ⟨i - 22, by omega⟩
    rwa [show 22 + (i - 22) = i by omega] at h
  by_cases h8 : i < 65
  · have h : check 3 (28 + (i - 28)) [] (nbr (28 + (i - 28))) = true := minorOK8 ⟨i - 28, by omega⟩
    rwa [show 28 + (i - 28) = i by omega] at h
  by_cases h9 : i < 110
  · have h : check 3 (65 + (i - 65)) [] (nbr (65 + (i - 65))) = true := minorOK9 ⟨i - 65, by omega⟩
    rwa [show 65 + (i - 65) = i by omega] at h
  by_cases h10 : i < 175
  · have h : check 3 (110 + (i - 110)) [] (nbr (110 + (i - 110))) = true := minorOK10 ⟨i - 110, by omega⟩
    rwa [show 110 + (i - 110) = i by omega] at h
  omega

end KAO

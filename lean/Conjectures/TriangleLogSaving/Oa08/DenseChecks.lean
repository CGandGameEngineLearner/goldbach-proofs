import Conjectures.TriangleLogSaving.Oa08.Dense

namespace OA08Frame

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block0 : ∀ z : Fin 2, rootTest (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block1 : ∀ z : Fin 1, rootTest (2 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block2 : ∀ z : Fin 1, rootTest (3 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block3 : ∀ z : Fin 1, rootTest (4 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block4 : ∀ z : Fin 1, rootTest (5 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block5 : ∀ z : Fin 1, rootTest (6 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block6 : ∀ z : Fin 1, rootTest (7 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block7 : ∀ z : Fin 1, rootTest (8 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block8 : ∀ z : Fin 30, rootTest (9 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block9 : ∀ z : Fin 30, rootTest (39 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block10 : ∀ z : Fin 17, rootTest (69 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block11 : ∀ z : Fin 4, rootTest (86 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block12 : ∀ z : Fin 4, rootTest (90 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block13 : ∀ z : Fin 3, rootTest (94 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block14 : ∀ z : Fin 4, rootTest (97 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block15 : ∀ z : Fin 3, rootTest (101 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block16 : ∀ z : Fin 2, rootTest (104 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block17 : ∀ z : Fin 3, rootTest (106 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block18 : ∀ z : Fin 4, rootTest (109 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block19 : ∀ z : Fin 30, rootTest (113 + z.val) = true := by decide +kernel

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma block20 : ∀ z : Fin 38, rootTest (143 + z.val) = true := by decide +kernel

lemma rootPass {i : ℕ} (hi : i < 181) : rootTest i = true := by
  by_cases h0 : i < 2
  · have h : rootTest (0 + (i - 0)) = true := block0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 3
  · have h : rootTest (2 + (i - 2)) = true := block1 ⟨i - 2, by omega⟩
    rwa [show 2 + (i - 2) = i by omega] at h
  by_cases h2 : i < 4
  · have h : rootTest (3 + (i - 3)) = true := block2 ⟨i - 3, by omega⟩
    rwa [show 3 + (i - 3) = i by omega] at h
  by_cases h3 : i < 5
  · have h : rootTest (4 + (i - 4)) = true := block3 ⟨i - 4, by omega⟩
    rwa [show 4 + (i - 4) = i by omega] at h
  by_cases h4 : i < 6
  · have h : rootTest (5 + (i - 5)) = true := block4 ⟨i - 5, by omega⟩
    rwa [show 5 + (i - 5) = i by omega] at h
  by_cases h5 : i < 7
  · have h : rootTest (6 + (i - 6)) = true := block5 ⟨i - 6, by omega⟩
    rwa [show 6 + (i - 6) = i by omega] at h
  by_cases h6 : i < 8
  · have h : rootTest (7 + (i - 7)) = true := block6 ⟨i - 7, by omega⟩
    rwa [show 7 + (i - 7) = i by omega] at h
  by_cases h7 : i < 9
  · have h : rootTest (8 + (i - 8)) = true := block7 ⟨i - 8, by omega⟩
    rwa [show 8 + (i - 8) = i by omega] at h
  by_cases h8 : i < 39
  · have h : rootTest (9 + (i - 9)) = true := block8 ⟨i - 9, by omega⟩
    rwa [show 9 + (i - 9) = i by omega] at h
  by_cases h9 : i < 69
  · have h : rootTest (39 + (i - 39)) = true := block9 ⟨i - 39, by omega⟩
    rwa [show 39 + (i - 39) = i by omega] at h
  by_cases h10 : i < 86
  · have h : rootTest (69 + (i - 69)) = true := block10 ⟨i - 69, by omega⟩
    rwa [show 69 + (i - 69) = i by omega] at h
  by_cases h11 : i < 90
  · have h : rootTest (86 + (i - 86)) = true := block11 ⟨i - 86, by omega⟩
    rwa [show 86 + (i - 86) = i by omega] at h
  by_cases h12 : i < 94
  · have h : rootTest (90 + (i - 90)) = true := block12 ⟨i - 90, by omega⟩
    rwa [show 90 + (i - 90) = i by omega] at h
  by_cases h13 : i < 97
  · have h : rootTest (94 + (i - 94)) = true := block13 ⟨i - 94, by omega⟩
    rwa [show 94 + (i - 94) = i by omega] at h
  by_cases h14 : i < 101
  · have h : rootTest (97 + (i - 97)) = true := block14 ⟨i - 97, by omega⟩
    rwa [show 97 + (i - 97) = i by omega] at h
  by_cases h15 : i < 104
  · have h : rootTest (101 + (i - 101)) = true := block15 ⟨i - 101, by omega⟩
    rwa [show 101 + (i - 101) = i by omega] at h
  by_cases h16 : i < 106
  · have h : rootTest (104 + (i - 104)) = true := block16 ⟨i - 104, by omega⟩
    rwa [show 104 + (i - 104) = i by omega] at h
  by_cases h17 : i < 109
  · have h : rootTest (106 + (i - 106)) = true := block17 ⟨i - 106, by omega⟩
    rwa [show 106 + (i - 106) = i by omega] at h
  by_cases h18 : i < 113
  · have h : rootTest (109 + (i - 109)) = true := block18 ⟨i - 109, by omega⟩
    rwa [show 109 + (i - 109) = i by omega] at h
  by_cases h19 : i < 143
  · have h : rootTest (113 + (i - 113)) = true := block19 ⟨i - 113, by omega⟩
    rwa [show 113 + (i - 113) = i by omega] at h
  have h : rootTest (143 + (i - 143)) = true := block20 ⟨i - 143, by omega⟩
  rwa [show 143 + (i - 143) = i by omega] at h

end OA08Frame

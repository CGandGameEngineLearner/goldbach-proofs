import Conjectures.TriangleLogSaving.Oa06.FixedPairs

namespace OA06Proof

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow2_0 : ∀ z : Fin 9, pairRow (60 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow2_1 : ∀ z : Fin 9, pairRow (69 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow2_2 : ∀ z : Fin 9, pairRow (78 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow2_3 : ∀ z : Fin 9, pairRow (87 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow2_4 : ∀ z : Fin 9, pairRow (96 + z.val) = true := by decide +kernel

lemma passRowSlice2 {x : ℕ} (hlo : 60 ≤ x) (hhi : x < 105) : pairRow x = true := by
  by_cases h0 : x < 69
  · have h : pairRow (60 + (x - 60)) = true := passRow2_0 ⟨x - 60, by omega⟩
    rwa [show 60 + (x - 60) = x by omega] at h
  by_cases h1 : x < 78
  · have h : pairRow (69 + (x - 69)) = true := passRow2_1 ⟨x - 69, by omega⟩
    rwa [show 69 + (x - 69) = x by omega] at h
  by_cases h2 : x < 87
  · have h : pairRow (78 + (x - 78)) = true := passRow2_2 ⟨x - 78, by omega⟩
    rwa [show 78 + (x - 78) = x by omega] at h
  by_cases h3 : x < 96
  · have h : pairRow (87 + (x - 87)) = true := passRow2_3 ⟨x - 87, by omega⟩
    rwa [show 87 + (x - 87) = x by omega] at h
  have h : pairRow (96 + (x - 96)) = true := passRow2_4 ⟨x - 96, by omega⟩
  rwa [show 96 + (x - 96) = x by omega] at h

end OA06Proof

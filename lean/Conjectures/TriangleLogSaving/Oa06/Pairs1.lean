import Conjectures.TriangleLogSaving.Oa06.FixedPairs

namespace OA06Proof

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow1_0 : ∀ z : Fin 7, pairRow (25 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow1_1 : ∀ z : Fin 7, pairRow (32 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow1_2 : ∀ z : Fin 7, pairRow (39 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow1_3 : ∀ z : Fin 7, pairRow (46 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow1_4 : ∀ z : Fin 7, pairRow (53 + z.val) = true := by decide +kernel

lemma passRowSlice1 {x : ℕ} (hlo : 25 ≤ x) (hhi : x < 60) : pairRow x = true := by
  by_cases h0 : x < 32
  · have h : pairRow (25 + (x - 25)) = true := passRow1_0 ⟨x - 25, by omega⟩
    rwa [show 25 + (x - 25) = x by omega] at h
  by_cases h1 : x < 39
  · have h : pairRow (32 + (x - 32)) = true := passRow1_1 ⟨x - 32, by omega⟩
    rwa [show 32 + (x - 32) = x by omega] at h
  by_cases h2 : x < 46
  · have h : pairRow (39 + (x - 39)) = true := passRow1_2 ⟨x - 39, by omega⟩
    rwa [show 39 + (x - 39) = x by omega] at h
  by_cases h3 : x < 53
  · have h : pairRow (46 + (x - 46)) = true := passRow1_3 ⟨x - 46, by omega⟩
    rwa [show 46 + (x - 46) = x by omega] at h
  have h : pairRow (53 + (x - 53)) = true := passRow1_4 ⟨x - 53, by omega⟩
  rwa [show 53 + (x - 53) = x by omega] at h

end OA06Proof

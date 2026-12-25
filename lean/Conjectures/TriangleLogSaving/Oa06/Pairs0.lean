import Conjectures.TriangleLogSaving.Oa06.FixedPairs

namespace OA06Proof

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow0_0 : ∀ z : Fin 5, pairRow (0 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow0_1 : ∀ z : Fin 5, pairRow (5 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow0_2 : ∀ z : Fin 5, pairRow (10 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow0_3 : ∀ z : Fin 5, pairRow (15 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow0_4 : ∀ z : Fin 5, pairRow (20 + z.val) = true := by decide +kernel

lemma passRowSlice0 {x : ℕ} (hlo : 0 ≤ x) (hhi : x < 25) : pairRow x = true := by
  by_cases h0 : x < 5
  · have h : pairRow (0 + (x - 0)) = true := passRow0_0 ⟨x - 0, by omega⟩
    rwa [show 0 + (x - 0) = x by omega] at h
  by_cases h1 : x < 10
  · have h : pairRow (5 + (x - 5)) = true := passRow0_1 ⟨x - 5, by omega⟩
    rwa [show 5 + (x - 5) = x by omega] at h
  by_cases h2 : x < 15
  · have h : pairRow (10 + (x - 10)) = true := passRow0_2 ⟨x - 10, by omega⟩
    rwa [show 10 + (x - 10) = x by omega] at h
  by_cases h3 : x < 20
  · have h : pairRow (15 + (x - 15)) = true := passRow0_3 ⟨x - 15, by omega⟩
    rwa [show 15 + (x - 15) = x by omega] at h
  have h : pairRow (20 + (x - 20)) = true := passRow0_4 ⟨x - 20, by omega⟩
  rwa [show 20 + (x - 20) = x by omega] at h

end OA06Proof

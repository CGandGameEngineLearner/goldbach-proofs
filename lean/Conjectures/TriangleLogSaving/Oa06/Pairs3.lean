import Conjectures.TriangleLogSaving.Oa06.FixedPairs

namespace OA06Proof

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow3_0 : ∀ z : Fin 11, pairRow (105 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow3_1 : ∀ z : Fin 11, pairRow (116 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow3_2 : ∀ z : Fin 11, pairRow (127 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow3_3 : ∀ z : Fin 11, pairRow (138 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow3_4 : ∀ z : Fin 11, pairRow (149 + z.val) = true := by decide +kernel

set_option maxHeartbeats 235000000 in
set_option maxRecDepth 16384 in
lemma passRow3_5 : ∀ z : Fin 11, pairRow (160 + z.val) = true := by decide +kernel

lemma passRowSlice3 {x : ℕ} (hlo : 105 ≤ x) (hhi : x < 171) : pairRow x = true := by
  by_cases h0 : x < 116
  · have h : pairRow (105 + (x - 105)) = true := passRow3_0 ⟨x - 105, by omega⟩
    rwa [show 105 + (x - 105) = x by omega] at h
  by_cases h1 : x < 127
  · have h : pairRow (116 + (x - 116)) = true := passRow3_1 ⟨x - 116, by omega⟩
    rwa [show 116 + (x - 116) = x by omega] at h
  by_cases h2 : x < 138
  · have h : pairRow (127 + (x - 127)) = true := passRow3_2 ⟨x - 127, by omega⟩
    rwa [show 127 + (x - 127) = x by omega] at h
  by_cases h3 : x < 149
  · have h : pairRow (138 + (x - 138)) = true := passRow3_3 ⟨x - 138, by omega⟩
    rwa [show 138 + (x - 138) = x by omega] at h
  by_cases h4 : x < 160
  · have h : pairRow (149 + (x - 149)) = true := passRow3_4 ⟨x - 149, by omega⟩
    rwa [show 149 + (x - 149) = x by omega] at h
  have h : pairRow (160 + (x - 160)) = true := passRow3_5 ⟨x - 160, by omega⟩
  rwa [show 160 + (x - 160) = x by omega] at h

end OA06Proof

import Conjectures.TriangleLogSaving.Hj05.CodeTable

namespace H5

private def checkRows (s : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => (rowQR (s+j) == periodWord (primeAt (s+j))) && checkRows s j

private theorem rowFromCheck (s n : ℕ) (h : checkRows s n = true)
    (i : ℕ) (hl : s ≤ i) (hr : i < s+n) :
    rowQR i = periodWord (primeAt i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkRows, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (show i ≤ s+n by omega) with hi | rfl
    · exact ih h.2 hi
    · exact eq_of_beq h.1

private theorem fastCol_raw (i : ℕ) (hi : i < 127) : fastCol i = rawCol i := by
  unfold fastCol
  rw [ite_eq_right (show i ≠ 127 by omega)]
  have h (f : ℕ → ℕ) (j : ℕ) : (if i = j then f j else f i) = f i := by
    split
    · exact congrArg f (by assumption : i = j).symm
    · rfl
  simp only [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_0 : checkRows 0 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_4 : checkRows 4 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_8 : checkRows 8 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_12 : checkRows 12 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_16 : checkRows 16 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_20 : checkRows 20 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_24 : checkRows 24 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_28 : checkRows 28 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_32 : checkRows 32 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_36 : checkRows 36 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_40 : checkRows 40 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_44 : checkRows 44 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_48 : checkRows 48 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_52 : checkRows 52 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_56 : checkRows 56 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_60 : checkRows 60 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_64 : checkRows 64 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_68 : checkRows 68 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_72 : checkRows 72 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_76 : checkRows 76 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_80 : checkRows 80 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_84 : checkRows 84 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_88 : checkRows 88 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_92 : checkRows 92 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_96 : checkRows 96 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_100 : checkRows 100 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_104 : checkRows 104 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_108 : checkRows 108 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_112 : checkRows 112 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_116 : checkRows 116 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_120 : checkRows 120 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rows_124 : checkRows 124 3 = true := by
  decide +kernel

theorem table_ok (i : ℕ) (hi : i < 127) :
    rowQR i = periodWord (primeAt i) := by
  by_cases h64 : i < 64
  · by_cases h32 : i < 32
    · by_cases h16 : i < 16
      · by_cases h8 : i < 8
        · by_cases h4 : i < 4
          · exact rowFromCheck 0 4 rows_0 i (Nat.zero_le _) h4
          · exact rowFromCheck 4 4 rows_4 i (Nat.le_of_not_gt h4) h8
        · by_cases h12 : i < 12
          · exact rowFromCheck 8 4 rows_8 i (Nat.le_of_not_gt h8) h12
          · exact rowFromCheck 12 4 rows_12 i (Nat.le_of_not_gt h12) h16
      · by_cases h24 : i < 24
        · by_cases h20 : i < 20
          · exact rowFromCheck 16 4 rows_16 i (Nat.le_of_not_gt h16) h20
          · exact rowFromCheck 20 4 rows_20 i (Nat.le_of_not_gt h20) h24
        · by_cases h28 : i < 28
          · exact rowFromCheck 24 4 rows_24 i (Nat.le_of_not_gt h24) h28
          · exact rowFromCheck 28 4 rows_28 i (Nat.le_of_not_gt h28) h32
    · by_cases h48 : i < 48
      · by_cases h40 : i < 40
        · by_cases h36 : i < 36
          · exact rowFromCheck 32 4 rows_32 i (Nat.le_of_not_gt h32) h36
          · exact rowFromCheck 36 4 rows_36 i (Nat.le_of_not_gt h36) h40
        · by_cases h44 : i < 44
          · exact rowFromCheck 40 4 rows_40 i (Nat.le_of_not_gt h40) h44
          · exact rowFromCheck 44 4 rows_44 i (Nat.le_of_not_gt h44) h48
      · by_cases h56 : i < 56
        · by_cases h52 : i < 52
          · exact rowFromCheck 48 4 rows_48 i (Nat.le_of_not_gt h48) h52
          · exact rowFromCheck 52 4 rows_52 i (Nat.le_of_not_gt h52) h56
        · by_cases h60 : i < 60
          · exact rowFromCheck 56 4 rows_56 i (Nat.le_of_not_gt h56) h60
          · exact rowFromCheck 60 4 rows_60 i (Nat.le_of_not_gt h60) h64
  · by_cases h96 : i < 96
    · by_cases h80 : i < 80
      · by_cases h72 : i < 72
        · by_cases h68 : i < 68
          · exact rowFromCheck 64 4 rows_64 i (Nat.le_of_not_gt h64) h68
          · exact rowFromCheck 68 4 rows_68 i (Nat.le_of_not_gt h68) h72
        · by_cases h76 : i < 76
          · exact rowFromCheck 72 4 rows_72 i (Nat.le_of_not_gt h72) h76
          · exact rowFromCheck 76 4 rows_76 i (Nat.le_of_not_gt h76) h80
      · by_cases h88 : i < 88
        · by_cases h84 : i < 84
          · exact rowFromCheck 80 4 rows_80 i (Nat.le_of_not_gt h80) h84
          · exact rowFromCheck 84 4 rows_84 i (Nat.le_of_not_gt h84) h88
        · by_cases h92 : i < 92
          · exact rowFromCheck 88 4 rows_88 i (Nat.le_of_not_gt h88) h92
          · exact rowFromCheck 92 4 rows_92 i (Nat.le_of_not_gt h92) h96
    · by_cases h112 : i < 112
      · by_cases h104 : i < 104
        · by_cases h100 : i < 100
          · exact rowFromCheck 96 4 rows_96 i (Nat.le_of_not_gt h96) h100
          · exact rowFromCheck 100 4 rows_100 i (Nat.le_of_not_gt h100) h104
        · by_cases h108 : i < 108
          · exact rowFromCheck 104 4 rows_104 i (Nat.le_of_not_gt h104) h108
          · exact rowFromCheck 108 4 rows_108 i (Nat.le_of_not_gt h108) h112
      · by_cases h120 : i < 120
        · by_cases h116 : i < 116
          · exact rowFromCheck 112 4 rows_112 i (Nat.le_of_not_gt h112) h116
          · exact rowFromCheck 116 4 rows_116 i (Nat.le_of_not_gt h116) h120
        · by_cases h124 : i < 124
          · exact rowFromCheck 120 4 rows_120 i (Nat.le_of_not_gt h120) h124
          · exact rowFromCheck 124 3 rows_124 i (Nat.le_of_not_gt h124) hi

theorem fastCol_ok (i : ℕ) (hi : i < 127) :
    fastCol i = columns (primeAt i) := by
  rw [fastCol_raw i hi, rawCol, table_ok i hi, columns]

end H5

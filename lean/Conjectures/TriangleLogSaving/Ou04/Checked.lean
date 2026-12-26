import Conjectures.TriangleLogSaving.Ou04.Frames
namespace Seven.Gale

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked0 : Cover.check eval 0 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked260 : Cover.check eval 260 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked520 : Cover.check eval 520 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked780 : Cover.check eval 780 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked1040 : Cover.check eval 1040 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked1300 : Cover.check eval 1300 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked1560 : Cover.check eval 1560 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked1820 : Cover.check eval 1820 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked2080 : Cover.check eval 2080 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked2340 : Cover.check eval 2340 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked2600 : Cover.check eval 2600 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked2860 : Cover.check eval 2860 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked3120 : Cover.check eval 3120 260 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
theorem checked3380 : Cover.check eval 3380 91 = true := by decide +kernel

theorem tested (k : ℕ) (hk : k < 3471) : eval (Cover.frame k) = true := by
  by_cases h260 : k < 260
  · exact Cover.check_sound checked0 (by omega) h260
  by_cases h520 : k < 520
  · exact Cover.check_sound checked260 (by omega) h520
  by_cases h780 : k < 780
  · exact Cover.check_sound checked520 (by omega) h780
  by_cases h1040 : k < 1040
  · exact Cover.check_sound checked780 (by omega) h1040
  by_cases h1300 : k < 1300
  · exact Cover.check_sound checked1040 (by omega) h1300
  by_cases h1560 : k < 1560
  · exact Cover.check_sound checked1300 (by omega) h1560
  by_cases h1820 : k < 1820
  · exact Cover.check_sound checked1560 (by omega) h1820
  by_cases h2080 : k < 2080
  · exact Cover.check_sound checked1820 (by omega) h2080
  by_cases h2340 : k < 2340
  · exact Cover.check_sound checked2080 (by omega) h2340
  by_cases h2600 : k < 2600
  · exact Cover.check_sound checked2340 (by omega) h2600
  by_cases h2860 : k < 2860
  · exact Cover.check_sound checked2600 (by omega) h2860
  by_cases h3120 : k < 3120
  · exact Cover.check_sound checked2860 (by omega) h3120
  by_cases h3380 : k < 3380
  · exact Cover.check_sound checked3120 (by omega) h3380
  exact Cover.check_sound checked3380 (by omega) hk
end Seven.Gale

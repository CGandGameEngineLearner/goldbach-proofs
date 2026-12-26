import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify306 : CheckedRange 23840 23892 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify307 : CheckedRange 23892 23943 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify308 : CheckedRange 23943 23973 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify309 : CheckedRange 23973 24024 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify310 : CheckedRange 24024 24077 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify311 : CheckedRange 24077 24129 := by decide +kernel

theorem span51 : CheckedRange 23840 24129 :=
  (CheckedRange.merge (CheckedRange.merge verify306 (CheckedRange.merge verify307 verify308)) (CheckedRange.merge verify309 (CheckedRange.merge verify310 verify311)))
end TapeRigidity.JD04.Scan
end

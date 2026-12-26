import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify084 : CheckedRange 8315 8392 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify085 : CheckedRange 8392 8463 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify086 : CheckedRange 8463 8530 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify087 : CheckedRange 8530 8572 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify088 : CheckedRange 8572 8619 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify089 : CheckedRange 8619 8678 := by decide +kernel

theorem span14 : CheckedRange 8315 8678 :=
  (CheckedRange.merge (CheckedRange.merge verify084 (CheckedRange.merge verify085 verify086)) (CheckedRange.merge verify087 (CheckedRange.merge verify088 verify089)))
end TapeRigidity.JD04.Scan
end

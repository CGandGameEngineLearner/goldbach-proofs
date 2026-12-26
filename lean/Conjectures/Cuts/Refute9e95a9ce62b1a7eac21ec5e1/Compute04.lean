import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify024 : CheckedRange 4593 4629 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify025 : CheckedRange 4629 4682 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify026 : CheckedRange 4682 4749 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify027 : CheckedRange 4749 4792 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify028 : CheckedRange 4792 4869 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify029 : CheckedRange 4869 4941 := by decide +kernel

theorem span04 : CheckedRange 4593 4941 :=
  (CheckedRange.merge (CheckedRange.merge verify024 (CheckedRange.merge verify025 verify026)) (CheckedRange.merge verify027 (CheckedRange.merge verify028 verify029)))
end TapeRigidity.JD04.Scan
end

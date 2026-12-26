import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify072 : CheckedRange 7516 7576 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify073 : CheckedRange 7576 7625 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify074 : CheckedRange 7625 7681 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify075 : CheckedRange 7681 7740 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify076 : CheckedRange 7740 7813 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify077 : CheckedRange 7813 7911 := by decide +kernel

theorem span12 : CheckedRange 7516 7911 :=
  (CheckedRange.merge (CheckedRange.merge verify072 (CheckedRange.merge verify073 verify074)) (CheckedRange.merge verify075 (CheckedRange.merge verify076 verify077)))
end TapeRigidity.JD04.Scan
end

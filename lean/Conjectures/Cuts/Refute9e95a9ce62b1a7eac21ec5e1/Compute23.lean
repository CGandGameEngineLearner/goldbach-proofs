import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify138 : CheckedRange 11660 11747 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify139 : CheckedRange 11747 11834 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify140 : CheckedRange 11834 11940 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify141 : CheckedRange 11940 12011 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify142 : CheckedRange 12011 12098 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify143 : CheckedRange 12098 12179 := by decide +kernel

theorem span23 : CheckedRange 11660 12179 :=
  (CheckedRange.merge (CheckedRange.merge verify138 (CheckedRange.merge verify139 verify140)) (CheckedRange.merge verify141 (CheckedRange.merge verify142 verify143)))
end TapeRigidity.JD04.Scan
end

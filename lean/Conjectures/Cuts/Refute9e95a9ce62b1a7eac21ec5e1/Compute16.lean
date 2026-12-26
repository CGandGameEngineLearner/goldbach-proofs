import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify096 : CheckedRange 9007 9066 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify097 : CheckedRange 9066 9123 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify098 : CheckedRange 9123 9192 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify099 : CheckedRange 9192 9256 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify100 : CheckedRange 9256 9308 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify101 : CheckedRange 9308 9352 := by decide +kernel

theorem span16 : CheckedRange 9007 9352 :=
  (CheckedRange.merge (CheckedRange.merge verify096 (CheckedRange.merge verify097 verify098)) (CheckedRange.merge verify099 (CheckedRange.merge verify100 verify101)))
end TapeRigidity.JD04.Scan
end

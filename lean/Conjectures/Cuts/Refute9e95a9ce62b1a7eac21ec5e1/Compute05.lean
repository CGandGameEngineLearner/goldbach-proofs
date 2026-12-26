import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify030 : CheckedRange 4941 5002 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify031 : CheckedRange 5002 5049 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify032 : CheckedRange 5049 5095 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify033 : CheckedRange 5095 5154 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify034 : CheckedRange 5154 5203 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify035 : CheckedRange 5203 5267 := by decide +kernel

theorem span05 : CheckedRange 4941 5267 :=
  (CheckedRange.merge (CheckedRange.merge verify030 (CheckedRange.merge verify031 verify032)) (CheckedRange.merge verify033 (CheckedRange.merge verify034 verify035)))
end TapeRigidity.JD04.Scan
end

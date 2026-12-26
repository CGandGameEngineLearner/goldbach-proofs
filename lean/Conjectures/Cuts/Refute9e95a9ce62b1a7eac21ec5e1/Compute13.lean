import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify078 : CheckedRange 7911 7964 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify079 : CheckedRange 7964 8023 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify080 : CheckedRange 8023 8107 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify081 : CheckedRange 8107 8191 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify082 : CheckedRange 8191 8252 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify083 : CheckedRange 8252 8315 := by decide +kernel

theorem span13 : CheckedRange 7911 8315 :=
  (CheckedRange.merge (CheckedRange.merge verify078 (CheckedRange.merge verify079 verify080)) (CheckedRange.merge verify081 (CheckedRange.merge verify082 verify083)))
end TapeRigidity.JD04.Scan
end

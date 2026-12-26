import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify006 : CheckedRange 3835 3860 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify007 : CheckedRange 3860 3901 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify008 : CheckedRange 3901 3944 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify009 : CheckedRange 3944 3994 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify010 : CheckedRange 3994 4025 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify011 : CheckedRange 4025 4063 := by decide +kernel

theorem span01 : CheckedRange 3835 4063 :=
  (CheckedRange.merge (CheckedRange.merge verify006 (CheckedRange.merge verify007 verify008)) (CheckedRange.merge verify009 (CheckedRange.merge verify010 verify011)))
end TapeRigidity.JD04.Scan
end

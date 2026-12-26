import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify066 : CheckedRange 7160 7214 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify067 : CheckedRange 7214 7270 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify068 : CheckedRange 7270 7320 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify069 : CheckedRange 7320 7392 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify070 : CheckedRange 7392 7452 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify071 : CheckedRange 7452 7516 := by decide +kernel

theorem span11 : CheckedRange 7160 7516 :=
  (CheckedRange.merge (CheckedRange.merge verify066 (CheckedRange.merge verify067 verify068)) (CheckedRange.merge verify069 (CheckedRange.merge verify070 verify071)))
end TapeRigidity.JD04.Scan
end

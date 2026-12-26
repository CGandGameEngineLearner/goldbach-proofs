import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify294 : CheckedRange 22822 22937 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify295 : CheckedRange 22937 22997 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify296 : CheckedRange 22997 23089 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify297 : CheckedRange 23089 23180 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify298 : CheckedRange 23180 23257 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify299 : CheckedRange 23257 23347 := by decide +kernel

theorem span49 : CheckedRange 22822 23347 :=
  (CheckedRange.merge (CheckedRange.merge verify294 (CheckedRange.merge verify295 verify296)) (CheckedRange.merge verify297 (CheckedRange.merge verify298 verify299)))
end TapeRigidity.JD04.Scan
end

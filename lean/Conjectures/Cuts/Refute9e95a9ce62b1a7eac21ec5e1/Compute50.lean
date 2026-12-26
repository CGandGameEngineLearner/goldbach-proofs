import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify300 : CheckedRange 23347 23426 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify301 : CheckedRange 23426 23500 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify302 : CheckedRange 23500 23593 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify303 : CheckedRange 23593 23713 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify304 : CheckedRange 23713 23804 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify305 : CheckedRange 23804 23840 := by decide +kernel

theorem span50 : CheckedRange 23347 23840 :=
  (CheckedRange.merge (CheckedRange.merge verify300 (CheckedRange.merge verify301 verify302)) (CheckedRange.merge verify303 (CheckedRange.merge verify304 verify305)))
end TapeRigidity.JD04.Scan
end

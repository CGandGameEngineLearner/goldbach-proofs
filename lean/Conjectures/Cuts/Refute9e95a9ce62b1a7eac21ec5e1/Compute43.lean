import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify258 : CheckedRange 20165 20262 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify259 : CheckedRange 20262 20354 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify260 : CheckedRange 20354 20459 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify261 : CheckedRange 20459 20562 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify262 : CheckedRange 20562 20651 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify263 : CheckedRange 20651 20759 := by decide +kernel

theorem span43 : CheckedRange 20165 20759 :=
  (CheckedRange.merge (CheckedRange.merge verify258 (CheckedRange.merge verify259 verify260)) (CheckedRange.merge verify261 (CheckedRange.merge verify262 verify263)))
end TapeRigidity.JD04.Scan
end

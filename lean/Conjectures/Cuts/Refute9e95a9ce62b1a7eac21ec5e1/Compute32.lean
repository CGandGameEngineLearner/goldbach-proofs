import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify192 : CheckedRange 15209 15270 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify193 : CheckedRange 15270 15350 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify194 : CheckedRange 15350 15437 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify195 : CheckedRange 15437 15501 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify196 : CheckedRange 15501 15560 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify197 : CheckedRange 15560 15604 := by decide +kernel

theorem span32 : CheckedRange 15209 15604 :=
  (CheckedRange.merge (CheckedRange.merge verify192 (CheckedRange.merge verify193 verify194)) (CheckedRange.merge verify195 (CheckedRange.merge verify196 verify197)))
end TapeRigidity.JD04.Scan
end

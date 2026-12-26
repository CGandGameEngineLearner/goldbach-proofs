import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify162 : CheckedRange 13273 13333 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify163 : CheckedRange 13333 13418 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify164 : CheckedRange 13418 13512 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify165 : CheckedRange 13512 13583 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify166 : CheckedRange 13583 13670 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify167 : CheckedRange 13670 13728 := by decide +kernel

theorem span27 : CheckedRange 13273 13728 :=
  (CheckedRange.merge (CheckedRange.merge verify162 (CheckedRange.merge verify163 verify164)) (CheckedRange.merge verify165 (CheckedRange.merge verify166 verify167)))
end TapeRigidity.JD04.Scan
end

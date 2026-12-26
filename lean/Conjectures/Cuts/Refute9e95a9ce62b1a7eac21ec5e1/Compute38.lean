import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify228 : CheckedRange 17827 17926 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify229 : CheckedRange 17926 18055 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify230 : CheckedRange 18055 18153 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify231 : CheckedRange 18153 18256 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify232 : CheckedRange 18256 18333 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify233 : CheckedRange 18333 18392 := by decide +kernel

theorem span38 : CheckedRange 17827 18392 :=
  (CheckedRange.merge (CheckedRange.merge verify228 (CheckedRange.merge verify229 verify230)) (CheckedRange.merge verify231 (CheckedRange.merge verify232 verify233)))
end TapeRigidity.JD04.Scan
end

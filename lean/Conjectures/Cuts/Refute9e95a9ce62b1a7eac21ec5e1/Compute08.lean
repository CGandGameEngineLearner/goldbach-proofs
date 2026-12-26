import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify048 : CheckedRange 6063 6110 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify049 : CheckedRange 6110 6154 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify050 : CheckedRange 6154 6238 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify051 : CheckedRange 6238 6295 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify052 : CheckedRange 6295 6343 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify053 : CheckedRange 6343 6415 := by decide +kernel

theorem span08 : CheckedRange 6063 6415 :=
  (CheckedRange.merge (CheckedRange.merge verify048 (CheckedRange.merge verify049 verify050)) (CheckedRange.merge verify051 (CheckedRange.merge verify052 verify053)))
end TapeRigidity.JD04.Scan
end

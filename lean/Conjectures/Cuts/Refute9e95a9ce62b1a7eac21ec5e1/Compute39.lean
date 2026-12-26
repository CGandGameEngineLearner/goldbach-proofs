import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify234 : CheckedRange 18392 18419 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify235 : CheckedRange 18419 18457 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify236 : CheckedRange 18457 18513 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify237 : CheckedRange 18513 18554 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify238 : CheckedRange 18554 18602 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify239 : CheckedRange 18602 18654 := by decide +kernel

theorem span39 : CheckedRange 18392 18654 :=
  (CheckedRange.merge (CheckedRange.merge verify234 (CheckedRange.merge verify235 verify236)) (CheckedRange.merge verify237 (CheckedRange.merge verify238 verify239)))
end TapeRigidity.JD04.Scan
end

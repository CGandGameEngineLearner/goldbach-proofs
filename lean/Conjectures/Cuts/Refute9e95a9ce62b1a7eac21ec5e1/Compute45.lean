import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify270 : CheckedRange 21134 21195 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify271 : CheckedRange 21195 21262 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify272 : CheckedRange 21262 21309 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify273 : CheckedRange 21309 21374 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify274 : CheckedRange 21374 21434 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify275 : CheckedRange 21434 21540 := by decide +kernel

theorem span45 : CheckedRange 21134 21540 :=
  (CheckedRange.merge (CheckedRange.merge verify270 (CheckedRange.merge verify271 verify272)) (CheckedRange.merge verify273 (CheckedRange.merge verify274 verify275)))
end TapeRigidity.JD04.Scan
end

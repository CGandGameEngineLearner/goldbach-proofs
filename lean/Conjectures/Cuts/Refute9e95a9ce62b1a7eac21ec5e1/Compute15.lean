import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify090 : CheckedRange 8678 8736 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify091 : CheckedRange 8736 8784 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify092 : CheckedRange 8784 8843 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify093 : CheckedRange 8843 8912 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify094 : CheckedRange 8912 8956 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify095 : CheckedRange 8956 9007 := by decide +kernel

theorem span15 : CheckedRange 8678 9007 :=
  (CheckedRange.merge (CheckedRange.merge verify090 (CheckedRange.merge verify091 verify092)) (CheckedRange.merge verify093 (CheckedRange.merge verify094 verify095)))
end TapeRigidity.JD04.Scan
end

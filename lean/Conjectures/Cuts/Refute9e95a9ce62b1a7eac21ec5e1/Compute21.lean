import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify126 : CheckedRange 10862 10925 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify127 : CheckedRange 10925 10965 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify128 : CheckedRange 10965 11013 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify129 : CheckedRange 11013 11084 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify130 : CheckedRange 11084 11133 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify131 : CheckedRange 11133 11192 := by decide +kernel

theorem span21 : CheckedRange 10862 11192 :=
  (CheckedRange.merge (CheckedRange.merge verify126 (CheckedRange.merge verify127 verify128)) (CheckedRange.merge verify129 (CheckedRange.merge verify130 verify131)))
end TapeRigidity.JD04.Scan
end

import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify042 : CheckedRange 5660 5723 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify043 : CheckedRange 5723 5796 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify044 : CheckedRange 5796 5870 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify045 : CheckedRange 5870 5925 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify046 : CheckedRange 5925 6003 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify047 : CheckedRange 6003 6063 := by decide +kernel

theorem span07 : CheckedRange 5660 6063 :=
  (CheckedRange.merge (CheckedRange.merge verify042 (CheckedRange.merge verify043 verify044)) (CheckedRange.merge verify045 (CheckedRange.merge verify046 verify047)))
end TapeRigidity.JD04.Scan
end

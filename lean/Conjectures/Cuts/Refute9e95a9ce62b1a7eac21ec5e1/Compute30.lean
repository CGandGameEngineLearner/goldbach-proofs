import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify180 : CheckedRange 14420 14503 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify181 : CheckedRange 14503 14559 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify182 : CheckedRange 14559 14611 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify183 : CheckedRange 14611 14683 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify184 : CheckedRange 14683 14750 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify185 : CheckedRange 14750 14821 := by decide +kernel

theorem span30 : CheckedRange 14420 14821 :=
  (CheckedRange.merge (CheckedRange.merge verify180 (CheckedRange.merge verify181 verify182)) (CheckedRange.merge verify183 (CheckedRange.merge verify184 verify185)))
end TapeRigidity.JD04.Scan
end

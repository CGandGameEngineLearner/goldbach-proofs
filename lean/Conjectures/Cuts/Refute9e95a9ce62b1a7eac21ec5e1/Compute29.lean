import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify174 : CheckedRange 14115 14154 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify175 : CheckedRange 14154 14210 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify176 : CheckedRange 14210 14253 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify177 : CheckedRange 14253 14283 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify178 : CheckedRange 14283 14346 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify179 : CheckedRange 14346 14420 := by decide +kernel

theorem span29 : CheckedRange 14115 14420 :=
  (CheckedRange.merge (CheckedRange.merge verify174 (CheckedRange.merge verify175 verify176)) (CheckedRange.merge verify177 (CheckedRange.merge verify178 verify179)))
end TapeRigidity.JD04.Scan
end

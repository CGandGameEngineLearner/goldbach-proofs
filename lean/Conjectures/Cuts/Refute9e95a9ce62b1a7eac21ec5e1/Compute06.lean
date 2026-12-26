import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify036 : CheckedRange 5267 5332 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify037 : CheckedRange 5332 5398 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify038 : CheckedRange 5398 5464 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify039 : CheckedRange 5464 5525 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify040 : CheckedRange 5525 5580 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify041 : CheckedRange 5580 5660 := by decide +kernel

theorem span06 : CheckedRange 5267 5660 :=
  (CheckedRange.merge (CheckedRange.merge verify036 (CheckedRange.merge verify037 verify038)) (CheckedRange.merge verify039 (CheckedRange.merge verify040 verify041)))
end TapeRigidity.JD04.Scan
end

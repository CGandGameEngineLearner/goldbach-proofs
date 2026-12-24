import Conjectures.TriangleLogSaving.Kb02.Frame
/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's Jr06 in goldbach-proofs. The design, supports
and group labelling here pertain to the modified supports of Kb02. -/
namespace Extra
open Finset
open JRSeven (D)
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
lemma checked3 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (105 + z.val) x := by decide +kernel
end Extra

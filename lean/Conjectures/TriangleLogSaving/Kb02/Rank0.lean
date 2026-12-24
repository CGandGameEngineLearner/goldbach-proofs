import Conjectures.TriangleLogSaving.Kb02.Frame
/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's Jr06 in goldbach-proofs. The design, supports
and group labelling here pertain to the modified supports of Kb02. -/
namespace Extra
open Finset
open JRSeven (D)
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 16384 in
lemma sums : ∀ j : Fin 176, (∑ i ∈ I, adj j i) = total j := by decide +kernel
end Extra

import Conjectures.MathEncyclopedia.ExactRank28.Project

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/
/-
The integer relations were re-encoded and elimination recalculated for this proof.
Relation sources include Klagsbrun, Sherman and Weigandt and the Elkies rank 28
project by Touko Ursin. No license is claimed for the mathematical pairs.
Full provenance and licensing information appear in the entry file.
-/

namespace Elkies28.Cert.Stored
set_option maxHeartbeats 3300000 in
set_option maxRecDepth 70000 in
theorem passedB : partB data chart second = true := by decide +kernel
end Elkies28.Cert.Stored

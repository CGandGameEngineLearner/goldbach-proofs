import Mathlib
import Conjectures.Bsd.ClosurePatchShaFaithful
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part007
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part092
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part103
-- SPDX-License-Identifier: Apache-2.0

/- The finite-model argument for the projective reduction applies to any abelian
   variety. This gives the required conclusion for every allowed base change. -/
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 18000 in
theorem Conjectures.Bsd.PatchShaAvAfterBaseChange :
    Conjectures.Bsd.PatchShaFaithful.ShaAVAfterBaseChangeTheorem := by
  exact Conjectures.Bsd.ViaFiniteArenaBc.abelian
    (Conjectures.Bsd.ShaAvArenaV2.scalarKitsBc OAI.NumberTheory.RFS.arenaTheoryBc)

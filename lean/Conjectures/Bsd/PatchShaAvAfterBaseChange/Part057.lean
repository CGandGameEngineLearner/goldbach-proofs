import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part044
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part049
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part054
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part056
-- SPDX-License-Identifier: Apache-2.0

-- Proof
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Proof.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits NSA Jets Arch

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3500000 in
instance archTheoryVBc  : ArchTheoryVBc where
  prepare {u D S} t _ m J {s} W {M} l N _ hm hN := by
    let j := dyLen D.n (seedScaleVBc u s)
    have hj : Sized D.n j (seedScaleVBc u s) := dyLen_spec D.large (seedScale_posVBc u W.pos)
    have hB : SmallPort (HCoordVBc u (seedGridVBc u) j) D.n :=
      (SmallPort.gridVBc u D.large (seedGrid_dyadicVBc u)).prod (hj.smallPadVBc _)
    obtain ⟨q,ho⟩ := D.room.fresh
      ((pool_smallVBc _ _ _ D.large W.pos).prod (u.k_sizedBc D.large W.pos).small) hB W.port
    obtain ⟨c⟩ : Nonempty (Canvas t (cellsVBc u) (widthVBc u s)) :=
      Canvas.nonempty _ (width_posVBc u W.pos) (NeZero.pos _)
    obtain ⟨Y,hs,hy⟩ := c.enlargeVBc hm J l W.pos hj q
    exact ⟨Y, descentVBc (chargeVBc t J W l) hm
      (c.seedVBc hm J W l hy q ho hs)
      (Canvas.start_roundVBc hm W l q ho hs hB)
      (c.comparator_foilVBc hm J l W hy) hN⟩

end OAI.NumberTheory.RFS
end

import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part073
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part076
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part064
-- SPDX-License-Identifier: Apache-2.0

-- ActivationProof
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Proof.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Filter



namespace Activation

variable {u : ParamV} {d : ActDataVBc u}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma activeV (kit : MatrixKitVBc d) (c : SceneVBc d) (v : VoucherVBc d c.q)
    (tensor : c.Tensor) (bill : v.plan.bill c.S.fee ≤ 21) :
    c.Active := by
  obtain ⟨budget,ticket⟩ := v.plan.pieces_le c.S.fee_nonneg bill
  rw [u.rbase_LBc] at budget ticket
  have low : c.critical.mass ≤ scale c.q * u.L ^ 4 :=
    (c.S.fee_ordinary c.slot).ge.trans budget
  have fine := v.mesh_large
  obtain ⟨Y,Z,h⟩ := PrimerTheoryVBc.primer c v.w kit.arch v.N fine tensor low
  have quiet := PulseTheoryVBc.quiet low h.pulse
  refine ⟨c.baseFlag v.N Z, ?_, h.signal_base, fun s => ?_⟩
  · obtain ⟨s,z⟩ := kit.idle c.M
    obtain ⟨T,p⟩ := kit.switch v.w c.l s
    rw [← c.idle p z]
    exact h.test v tensor ticket p
  · obtain ⟨T,p⟩ := kit.switch v.w c.l s
    exact ⟨c.printFlag v.N T Z, h.test v tensor ticket p, h.tracks fine p quiet⟩

end Activation

open Activation in

instance activationTheoryVBc : ActivationTheoryVBc where
  activate d kit := by
    let v (q : ℚ) : VoucherVBc d q := Classical.ofNonempty
    exact ⟨accountVBc v, fun c => activeV kit c (v c.q)⟩

end OAI.NumberTheory.RFS
end

import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part037
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part055
-- SPDX-License-Identifier: Apache-2.0

-- Charge
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Charge.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Arch

open OAI.NumberTheory.RankCircuits Jets Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma chargeVBc  {u : ParamV} {D : ActDataVBc u} {S : Square D.script}
    (t : Tape S) [t.Valid] (J : ArchKitVBc D.arena) {s : ℝ} (W : WorkshopVBc D s)
    {M : Type} (l : LayoutVBc u M) :
    StepChargeVBc t J W l := by
  intro i β axis z hz cz fz z' R
  have hc : InCap (-(C0Bc+r0Bc)) C0Bc ((blocksVBc t W).add z (fullVBc u)) := by
    refine Blocks.mix_cap _ fun k => (cz.shift (tilt _ k)).mono ?_ ?_
    · linarith only [show -r0Bc < tilt _ k from tilt_large k]
    · linarith only [tilt_nonpos k]
  have h := W.testO_flow J i axis l β
  rw [mul_add, ← add_assoc]
  refine (t.spread_ht_step (δ:=fundVBc u s * blurVBc u) (a:=-(C0Bc+r0Bc)) (c:=C0Bc) (σ:=fundVBc u s) (s:=fullVBc u) W.coarseProbe h.good ((W.testO_eligible ..).act t)
    (fun k => mul_nonpos_of_nonneg_of_nonpos (fund_posVBc u W.pos).le (tilt_nonpos k))
    (by have hs := W.pos; have hL := u.L_posBc; have hP := u.P_posBc; unfold fundVBc blurVBc; positivity) ?_ hz fz (by norm_num [r0Bc,C0Bc]) hc).trans
      (add_le_add le_rfl ?_)
  · intro p q y hy
    rw [mul_sub]
    exact h.cost (not_lt.mp (fun hk => hy (h.zero hk)))
  · rw [sub_neg_eq_add]
    exact charge_boundVBc u W.pos

end OAI.NumberTheory.RFS.Arch
end

import Conjectures.Bsd.ShaFinitenessNumberField.Part037
import Conjectures.Bsd.ShaFinitenessNumberField.Part055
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
lemma chargeV  {u : ParamV} {D : ActDataV u} {S : Square D.script}
    (t : Tape S) [t.Valid] (J : ArchKitV D.arena) {s : ℝ} (W : WorkshopV D s)
    {M : Type} (l : LayoutV u M) :
    StepChargeV t J W l := by
  intro i β axis z hz cz fz z' R
  have hc : InCap (-(C0+r0)) C0 ((blocksV t W).add z (fullV u)) := by
    refine Blocks.mix_cap _ fun k => (cz.shift (tilt _ k)).mono ?_ ?_
    · linarith only [show -r0 < tilt _ k from tilt_large k]
    · linarith only [tilt_nonpos k]
  have h := W.testO_flow J i axis l β
  rw [mul_add, ← add_assoc]
  refine (t.spread_ht_step (δ:=fundV u s * blurV u) (a:=-(C0+r0)) (c:=C0) (σ:=fundV u s) (s:=fullV u) W.coarseProbe h.good ((W.testO_eligible ..).act t)
    (fun k => mul_nonpos_of_nonneg_of_nonpos (fund_posV u W.pos).le (tilt_nonpos k))
    (by have hs := W.pos; have hL := u.L_pos; have hP := u.P_pos; unfold fundV blurV; positivity) ?_ hz fz (by norm_num [r0,C0]) hc).trans
      (add_le_add le_rfl ?_)
  · intro p q y hy
    rw [mul_sub]
    exact h.cost (not_lt.mp (fun hk => hy (h.zero hk)))
  · rw [sub_neg_eq_add]
    exact charge_boundV u W.pos

end OAI.NumberTheory.RFS.Arch
end

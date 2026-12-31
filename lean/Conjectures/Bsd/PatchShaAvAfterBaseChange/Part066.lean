import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part065
-- SPDX-License-Identifier: Apache-2.0

-- Screen
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Screen.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

abbrev screen (w) (x : c.Flag) := pushF (c.dose.bar c.slot w u.P) x

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem grade (w) : Grade u.P (c.dose.bar c.slot w u.P) :=
  (c.dose.can ..).grade_trace _ u.P_posBc.le

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem cut_screen (w x t) :
    cut (c.screen w x) t = c.dose.bar c.slot w u.P (cut x t) :=
  (c.grade w).toPush.cut_push ..

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

-- Dawn
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Dawn.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits EC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

namespace Activation.SceneVBc


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

abbrev dawn (w : FinEmb d.K d.arena.p) {t : ℝ} (ht : 0 ≤ t) : c.P.Eye :=
  c.P.dawn c.full ⟨_,w⟩ d.arena.unram ht

end Activation.SceneVBc
end OAI.NumberTheory.RFS
end
end

-- Day
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Day.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P102 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneVBc
open OAI.NumberTheory.RankCircuits EC


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma honors {T : d.script.Bop} (ht : T.Rat) (hs : T.Safe c.l.safe) (z) :
    c.S.Honors c.dose.hist z T := by
  intro m hm σ _
  have h : c.dose.hist.On (c.S.tape.Stable (T σ)) := by
    refine (c.S.on_charges ..).mpr fun v i => ?_
    refine c.stable_of_act (ht σ) (hs σ) (fun g hg => ?_) _
    rw [Meter.act, c.S.action]
    exact c.fixed hg v
  exact h m hm



set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma lo_large (q : ℚ) {a : ℝ} (ha : 8 * scale q * u.P ≤ a) :
    u.P ≤ (actSlot q).lo d.arena.p a := by
  rw [(actSlot q).lo_pos _ (show 0 ≤ a from (by have := scale_pos q; have := u.P_posBc; exact le_trans (by positivity) ha)),
    le_sub_iff_add_le, le_div_iff₀ (actSlot q).pos']
  have he : (actSlot q).err d.arena.p = Real.log d.arena.p.val := by
    rw [OAI.NumberTheory.RankCircuits.Square.Stamp.err, actSlot_t, actSlot_a,
      mul_div_cancel_left₀ _ (scale_pos _).ne']
  rw [he]
  apply le_trans (mul_le_mul (add_le_add le_rfl d.arena.p_small) (actSlot q).b_le
    (actSlot q).pos'.le (show 0 ≤ u.P + 2 * u.P from (by have := u.P_posBc; positivity)))
  rw [actSlot_a]
  exact le_trans ((by nlinarith only [u.ubPBc,u.P_posBc,scale_pos q])) ha

variable (w : FinEmb d.K d.arena.p)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
def day : c.P.Eye where
  family := c.S.bases c.dose.hist c.slot
  v := ⟨_,w⟩
  depth := u.P
  precision := 10 * scale c.q * u.P
  safe := c.l.safe
  depth_nn := u.P_posBc.le
  precision_nn := (by have := u.P_posBc; have := scale_pos c.q; positivity)
  power := fun _ hx =>
    Tower.Lat.down_anti _ (lo_large c.q ((by nlinarith only [u.ubPBc,u.P_posBc,scale_pos c.q])))
      ((c.dose.valid.plate c.slot).pow_lo ⟨_,w⟩ _ hx)
  sends h :=
    c.dose.valid.current.sends_bases_unram c.slot h.rat (c.honors h.rat h.safe _)
      d.arena.unram h.integral

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma iris_day (x : c.Flag) : (c.day w).iris x = c.screen w x := rfl

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

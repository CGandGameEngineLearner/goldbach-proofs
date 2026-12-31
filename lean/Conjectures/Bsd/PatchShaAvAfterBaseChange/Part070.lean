import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part058
-- SPDX-License-Identifier: Apache-2.0

-- Operator
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Operator.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)
variable (w : WorkshopVBc d (scale c.q)) (N : ℕ) [NeZero N]

set_option maxHeartbeats 800000 in
structure Operator (T : d.script.Bop) : Prop where
  eligible (σ) : Eligible d.n c.l.safe (T σ)
  onPool : Script.Bop.On (D:=d.script) (A:=Jets.PoolVBc u d.n (scale c.q)) w.pool T

namespace Operator

variable {c w} {T : d.script.Bop} (h : c.Operator w T)
include h

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma rat : T.Rat := fun σ => (h.eligible σ).rat

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma bijective : Function.Bijective (c.P.act T) :=
  c.full.uT h.eligible

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma commute {R : d.script.Bop} (p : R.Pure) (q : Script.Bop.On (D:=d.script) (A:=Jets.ProbeVBc u d.n (scale c.q)) w.probe R) : Commute T R :=
  (q.commute h.onPool p w.orth.symm).symm

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma stable_offset (t) : (c.P.act T).Stable (cut (c.offset w N) t) := by
  rw [cut_offset, ← Obj.Hom.map_top]
  exact Obj.Hom.Stable.top.map (c.P.act_commute h.rat (d.script.rat_lift (Op.rat_blocks ..))
    (h.commute (fun _ => Op.pure_blocks ..) (fun _ => OnPort.blocks ..))).eq

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma unwarp_offset : unwarp (c.P.act T) (c.offset w N) = c.offset w N :=
  unwarp_eq (h.stable_offset N)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma fresh {x : c.Flag} (k : ∀ t, c.P.Fresh w.probe (cut x t)) (t) :
    c.P.Fresh w.probe (cut (unwarp (c.P.act T) x) t) := by
  rw [cut_unwarp h.bijective]
  exact (k t).comap h.rat h.onPool w.orth.symm

end Operator

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma operator {w : WorkshopVBc d (scale c.q)} {J : ArchKitVBc d.arena}
    {s} {T} (h : SpecsVBc w J c.l s T) : c.Operator w T :=
  ⟨h.eligible,h.onPool⟩

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

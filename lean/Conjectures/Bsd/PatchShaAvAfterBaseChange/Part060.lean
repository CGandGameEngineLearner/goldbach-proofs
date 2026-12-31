import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part059
-- SPDX-License-Identifier: Apache-2.0

-- Critical
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Critical.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

abbrev critical := c.P.can (actSlot c.q).width

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma funded : c.critical.Funded := c.S.deg_le_ordinary _

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma goodCost : GoodCost c.critical.stock c.critical.debt :=
  c.funded.goodCost

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

-- Primer
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Primer.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Activation.SceneVBc


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

variable (w : WorkshopVBc d (scale c.q)) (J : ArchKitVBc d.arena)

def EndMove (s : SwitchV d.arena c.M) (σ : d.script.Br) (X : d.script.R)
    (g : Gate) : Prop :=
  (∃ t, EndpointVBc w J c.l s σ t X ∧
    g = permVBc d c.l σ * c.l.shift (fun m => -(∑ i, s.β i m • t i))) ∨
  (X = Op.gate c.l.dummyGate ∧ ∃ f, g = c.l.shift f * c.l.dummyGate)

def AtEnds (Y : c.Flag) : Prop :=
  ∀ (s : SwitchV d.arena c.M) (X : d.script.Bop) (G : d.script.Br → Gate)
    (F : Finset d.script.Br),
    (1 - 1 / u.X) * (Nat.card d.script.Br : ℝ) ≤ F.card →
    (∀ σ, Eligible d.n c.l.safe (X σ)) →
    (∀ σ ∈ F, c.EndMove w J s σ (X σ) (G σ)) →
    dist (unwarp (c.P.act X) Y) (c.P.route G Y) ^ 2 ≤ scale c.q / u.L ^ (0.1:ℝ)

def AtPaths (x : c.Flag) : Prop :=
  ∀ (s : SwitchV d.arena c.M) (X X' : d.script.Bop),
    (∀ σ, CloseVBc w J c.l s (X σ) (X' σ)) →
    gap (unwarp (c.P.act X) x) (unwarp (c.P.act X') x) ≤ scale c.q / u.P ^ (2*A)



structure Primer (N : ℕ) [NeZero N] (Y Z : c.Flag) : Prop where
  pulse : c.Pulse Y
  correlation : (actSlot c.q).width / u.Y ≤
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (c.P.route (permVBc d c.l) (clip Y (-C0Bc) C0Bc)) (c.showFlag (c.S.meter.f u.rbaseBc c.l.y))
  ends : c.AtEnds w J (clip Y (-C0Bc) C0Bc)
  close : dist Z (clip Y (-C0Bc) C0Bc) ^ 2 ≤ scale c.q / u.L ^ (0.1:ℝ)
  simple : Simple Z
  cap : InCap (-C0Bc) C0Bc Z
  mask (t) : c.S.Mask c.slot (cut Z t)
  fresh (t) : c.P.Fresh w.probe (cut Z t)
  clean : ∃ I : Finset ℕ, Disjoint I c.l.mark.bits ∧ ∀ t, c.Uncolored I c.l.mark.bits (cut Z t)
  cost : tally c.critical.balance Z (-C0Bc) C0Bc ≤ scale c.q * u.X
  paths : c.AtPaths w J (cadd Z (c.offset w N))

end Activation.SceneVBc

class PrimerTheoryVBc    : Prop where
  primer {u : ParamV} {d : ActDataVBc u} (c : Activation.SceneVBc d)
    (w : WorkshopVBc d (scale c.q)) (J : ArchKitVBc d.arena)
    (N : ℕ) [NeZero N] (fine : u.P ^ (100 * A) ≤ N)
    (T : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4) :
      ∃ Y Z, c.Primer w J N Y Z

end OAI.NumberTheory.RFS
end
end

-- Canvas
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Canvas.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section
namespace OAI.NumberTheory.RFS

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage.Obj Function



namespace Activation.SceneVBc
open OAI.NumberTheory.RankCircuits EC

variable  {u : ParamV} {d : ActDataVBc u}
variable {c : SceneVBc d} {I J : Finset ℕ}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma spec_stable_realize (Z : c.S.states) :
    SpecAction.Stable d.n c.P.vert (c.S.realize c.slot Z) := by
  intro f hf hp
  exact (c.S.tie.stable_view_iff _ (c.S.good Z) hf).mpr ((c.S.inv Z).stable hf hp)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma still_proj {f : d.script.R} (hf : f.Rat d.n) (hp : f.Pure) :
    c.Still I (c.P.vert f).range := by
  intro g _
  rw [← Hom.map_top]
  have h : c.P.vert (Op.gate g) * c.P.vert f = c.P.vert f * c.P.vert (Op.gate g) := by
    rw [← c.P.vert_mul (Op.rat_gate _) hf, ← c.P.vert_mul hf (Op.rat_gate _),
      (hp.commute g).eq]
  exact Hom.Stable.top.map h



set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma uncolored_proj {f : d.script.R} (hf : f.Rat d.n) (hp : f.Pure) :
    c.Uncolored I J (c.P.vert f).range :=
  .factor (still_proj hf hp) f.rank fun Z =>
    (c.full.specRank.len_map (spec_stable_realize Z) hf hp).2

variable (T : c.Tensor) (dI : Disjoint I J)

include T in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma still_recipe {Z} (hz : c.S.tape.Recipe c.S.raw I Z) :
    c.Still I (c.S.view c.slot Z) :=
  fun _ hg => (c.S.tie.stable_view_iff _ hz.fine.good (Op.rat_gate _)).mpr
    (hz.zDj (c.S.calibrated T.tensor) hg disjoint_compl_right)

include T dI in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma uncolored_recipe {Z} (hz : c.S.tape.Recipe c.S.raw I Z) :
    c.Uncolored I J (c.S.view c.slot Z) := by
  induction hz with
  | bot => rw [c.S.view_bot]; exact .bot
  | top => rw [c.S.view_top]; exact .top
  | ray hz r =>
    refine ⟨still_recipe T (.ray hz r), fun {x} hx => ?_⟩
    rw [c.S.eval_raw, c.S.cut_rawFlag]
    have hb := T.ch_on (c.site.meter.ch_eval hz)
    have he := T.block.pair_eq (Finset.disjoint_coe.mpr dI.symm)
      (hx.on T) (T.block.on_indic.mpr (hb r))
    rw [hx.len_zero, zero_mul] at he
    change pair _ (indic (c.S.realize _ _)) = _
    rw [indic, ← c.embed.toPush.push_ind, c.embed.pair_push]
    exact mul_eq_zero_of_right _ he
  | proj hf hp _ =>
    rw [← Hom.map_top, c.S.tie.view_map _ c.S.good_top hf.rat, c.S.view_top]
    exact uncolored_proj hf.rat hp

  | @map f hf Z hz ih =>
    refine ⟨still_recipe T (.map hf hz), fun {x} hx => ?_⟩
    rw [c.S.tie.view_map _ hz.fine.good hf.rat]
    have he : warp (c.P.vert f) (c.showFlag x) = c.showFlag x :=
      c.warp_show (d.script.rat_lift hf.rat) (fun _ => hf.supp)
        (fun _ hg => hx.fixed hg (Finset.disjoint_coe.mpr dI))
    rw [← he, ← warp_indic (c.S.zMg _ hf.rat hf.bij), pair_warp]
    exact ih.zero hx
  | inf h k ih ik =>
    rw [c.S.tie.view_inf _ h.fine.good k.fine.good]
    exact (ih.inf_sup T dI ik).1
  | sup h k ih ik =>
    rw [c.S.tie.view_sup _ h.fine.good k.fine.good]
    exact (ih.inf_sup T dI ik).2

end Activation.SceneVBc
end OAI.NumberTheory.RFS
end
end

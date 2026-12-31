import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part001
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part021
-- SPDX-License-Identifier: Apache-2.0

-- Scene
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Scene.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS.Activation

open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV}

structure SceneVBc (d : ActDataVBc u) where
  S : Model d.script
  menu : targetMenu ≤ S.menu
  q : ℚ
  M : Type
  α : Type
  l : LayoutVBc u M
  tag : VPlace d.K d.arena.p → M → α
  balanced (v) : Balanced (tag v ∘ l.mark)
  entropy_lo : u.h ≤ Real.log (Nat.card α)
  entropy_hi : Real.log (Nat.card α) ≤ u.L ^ (0.001:ℝ) * u.h

namespace SceneVBc
variable {d : ActDataVBc u} (c : SceneVBc d)

abbrev slot : c.S.menu := ⟨actSlot c.q, c.menu (actSlot_mem _)⟩

abbrev P := c.S.slot c.slot

abbrev Cut := c.P.obj.Cut

abbrev Flag := F c.Cut

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem full : c.P.Full := c.S.full _

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem vol : c.P.obj.vol = (actSlot c.q).width := c.S.slot_vol _

def marker (v : VPlace d.K d.arena.p) : c.S.State := c.S.meter.f u.rbaseBc (c.tag v ∘ c.l.mark)

def target (v : VPlace d.K d.arena.p) : c.S.State := dil (scale c.q * u.P * u.L) (c.marker v)

def cash : ℝ := scale c.q * u.P ^ 2 * u.L

def signal : c.S.State := dil (√u.gBc)⁻¹ (c.S.meter.read c.l.y)

abbrev showFlag (x : c.S.State) : c.Flag := pushF (c.S.realize c.slot) x

def key (w : FinEmb d.K d.arena.p) (σ : d.script.Br) : c.M → c.α :=
  c.tag (VPlace.mk (w.comp σ))

end SceneVBc
end OAI.NumberTheory.RFS.Activation
end
end

-- ActivationOffset
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Offset.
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

def racks : Blocks c.Cut (Fin N) :=
  c.P.specAction.blocks (w.label N)

def offset : c.Flag :=
  (c.racks w N).flag (tilt N)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cut_offset (t : ℝ) :
    cut (c.offset w N) t =
      (c.P.vert (Op.blocks (w.label N) {i | t ≤ tilt N i})).range :=
  c.P.specAction.cut_blocks_flag ..

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma simple_offset : Simple (c.offset w N) :=
  (c.racks w N).simple_flag ..

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cap_offset : InCap (-r0Bc) 0 (c.offset w N) :=
  (c.racks w N).mix_cap fun i =>
    ⟨anchor_mono (tilt_large i).le, anchor_mono (tilt_nonpos i)⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma fits_racks {x : c.Flag}
    (hx : ∀ t, c.P.Fresh w.probe (cut x t)) : (c.racks w N).Fits x :=
  fun t => (hx t).split _

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

-- Pulse
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Pulse.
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

structure Pulse (Y : c.Flag) : Prop where
  size_sq : size Y ^ 2 ≤ scale c.q
  fixed (g : d.script.Br → Gate) (hg : ∀ σ, (g σ).On c.l.mark.bits) :
    c.P.route g Y = Y
  ortho {x : c.S.State} (hx : c.S.meter.Ch c.l.mark.bits x) :
    pair Y (c.showFlag x) = 0
  absorb (v) (a : d.script.Br → c.α → u.ΓBc) :
    let H := cadd Y (c.showFlag (c.marker v))
    dist (c.P.route (fun σ => c.l.shift (a σ ∘ c.tag v)) H) H ^ 2 ≤
      scale c.q / u.L ^ (0.2:ℝ)

def ripple (w) (a : d.script.Br → c.α → u.ΓBc) (σ : d.script.Br) :=
  c.l.shift (a σ ∘ c.key w σ)

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

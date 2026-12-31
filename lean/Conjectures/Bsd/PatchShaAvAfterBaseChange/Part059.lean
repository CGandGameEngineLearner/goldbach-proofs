import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part058
-- SPDX-License-Identifier: Apache-2.0

-- Show
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Show.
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
variable (x y : c.S.State)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma embed : Embed (actSlot c.q).width (c.S.realize c.slot) :=
  c.S.embed_realize c.slot

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cut_show (t) : cut (c.showFlag x) t = c.S.realize c.slot (cut x t) :=
  c.embed.toPush.cut_push ..

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma size_show : size (c.showFlag x) = √((actSlot c.q).width) * size x := by
  apply (sq_eq_sq₀ (size_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (actSlot c.q).width_pos.le]
  exact c.embed.size_push_sq x

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma dist_sq_show : dist (c.showFlag x) (c.showFlag y) ^ 2 =
    (actSlot c.q).width * dist x y ^ 2 :=
  c.embed.dist_push_sq ..

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma len_show : len (c.showFlag x) = (actSlot c.q).width * len x :=
  c.embed.len_push ..

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma pair_show : pair (c.showFlag x) (c.showFlag y) = (actSlot c.q).width * pair x y :=
  c.embed.pair_push ..

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma show_cadd : c.showFlag (cadd x y) = cadd (c.showFlag x) (c.showFlag y) :=
  c.embed.push_cadd ..

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma show_zero : c.showFlag 0 = 0 := c.embed.toPush.push_zero

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma show_shift (r) : c.showFlag (shift x r) = shift (c.showFlag x) r :=
  c.embed.toPush.push_shift ..

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma show_dil (r) : c.showFlag (dil r x) = dil r (c.showFlag x) :=
  c.embed.toPush.push_dil ..

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma show_act (g) : c.showFlag (c.S.meter.act g x) =
    c.P.route (fun _ => g) (c.showFlag x) := by
  refine cut_ext fun _ => ?_
  rw [c.P.cut_route, c.cut_show, c.cut_show, Meter.act, cut_gateAct, c.S.action]
  exact c.S.realize_motion ..

variable {x} {b : d.script.Bop} {G : Set Gate}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma stable_of_act {f : d.script.R} (hf : f.Rat d.n)
    (hs : f.Supported G) (hi : ∀ g ∈ G, c.S.meter.act g x = x) (t) :
    c.S.tape.Stable f (cut x t : c.S.states).val := by
  refine (c.S.inv _).stable_of_supported hf hs fun g hg => ?_
  have he := congrArg (fun y => cut y t) (hi g hg)
  rw [Meter.act, cut_gateAct, c.S.action] at he
  exact (congrArg Subtype.val he).le

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma stable_show (hb : b.Rat)
    (hs : ∀ σ, (b σ).Supported G) (hi : ∀ g ∈ G, c.S.meter.act g x = x) (t) :
    (c.P.act b).Stable (cut (c.showFlag x) t) := by
  rw [c.cut_show]
  exact c.S.tie.stable_view_bop _ (c.S.good _) hb fun σ =>
    c.stable_of_act (hb σ) (hs σ) hi t

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma warp_show (hb : b.Rat) (hs : ∀ σ, (b σ).Supported G)
    (hi : ∀ g ∈ G, c.S.meter.act g x = x) :
    warp (c.P.act b) (c.showFlag x) = c.showFlag x :=
  warp_eq <| c.stable_show hb hs hi

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma route_show (g : d.script.Br → Gate)
    (hi : ∀ σ, c.S.meter.act (g σ) x = x) :
    c.P.route g (c.showFlag x) = c.showFlag x := by
  apply c.warp_show (G := Set.range g) (d.script.rat_gates _)
  · exact fun σ => (Op.supported_gate _).mono
      (Set.singleton_subset_iff.mpr (Set.mem_range_self σ))
  · rintro _ ⟨σ,rfl⟩; exact hi σ

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma ch_marker (v) : c.S.meter.Ch c.l.mark.bits (c.marker v) := by
  apply c.S.meter.ch_f _ (c.balanced v)
  intro _ _ h
  exact congrArg (c.tag v) (c.l.mark.dep h)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma ch_target (v) : c.S.meter.Ch c.l.mark.bits (c.target v) :=
  (c.ch_marker v).dil _

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

-- SceneSite
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.SceneSite.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

abbrev site := c.S.site d.arena.unram targetMenu

abbrev Tensor := TensorModel c.site

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

-- Uncolored
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Uncolored.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneVBc
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage.Obj


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

def Still (I : Finset ℕ) (X : c.Cut) : Prop :=
  ∀ g : Gate, g.On (I : Set ℕ)ᶜ → (c.P.vert (Op.gate g)).Stable X

variable {c} {I J : Finset ℕ} {X Y : c.Cut}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma Still.inf (h : c.Still I X) (k : c.Still I Y) : c.Still I (X ⊓ Y) :=
  fun g hg => (h g hg).inf (k g hg)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma Still.sup (h : c.Still I X) (k : c.Still I Y) : c.Still I (X ⊔ Y) :=
  fun g hg => (h g hg).sup (k g hg)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma Still.route (h : c.Still I X) {g : Gate} (hg : g.On (I : Set ℕ)ᶜ) :
    c.P.route (fun _ => g) (indic X) = indic X := by
  unfold BAction.route
  rw [warp_indic (c.P.gates_bijective _)]
  congr 1
  exact (h g hg).map_eq (c.P.vert_gate_bijective _).1

variable  {x : c.S.State}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma Still.nonpos (h : c.Still I X) (T : c.Tensor) (d : Disjoint I J)
    (hx : c.site.Marker J x) :
    pair (c.showFlag x) (indic X) ≤ 0 := by
  refine hx.replica T d (fun y => pair (c.showFlag y) (indic X))
      ?_ ?_ ?_ (√((actSlot c.q).width) * size (indic X)) ?_
  · erw [c.show_zero]
    simp
  · intro y z
    erw [c.show_cadd y z]
    exact pair_cadd ..
  · intro g hg
    change pair (c.showFlag (c.S.meter.act g x)) _ = _
    rw [c.show_act, ← h.route hg, c.P.pair_route, h.route hg]
  · intro y
    exact (pair_le ..).trans_eq (by erw [c.size_show]; exact mul_right_comm ..)

structure Uncolored (c : SceneVBc d) (I J : Finset ℕ) (X : c.Cut) : Prop where
  still : c.Still I X
  zero {x : c.S.State} (h : c.site.Marker J x) :
    pair (c.showFlag x) (indic X) = 0

namespace Uncolored

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma bot : c.Uncolored I J ⊥ where
  still _ _ := .bot
  zero _ := by rw [indic, ind_bot]; simp

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma top : c.Uncolored I J ⊤ where
  still _ _ := .top
  zero h := by erw [indic, ind_top, pair_anchor, c.len_show, h.len_zero]; ring

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma inf_sup (T : c.Tensor) (d : Disjoint I J)
    (h : c.Uncolored I J X) (k : c.Uncolored I J Y) :
    c.Uncolored I J (X ⊓ Y) ∧ c.Uncolored I J (X ⊔ Y) := by
  have hi := h.still.inf k.still
  have hs := h.still.sup k.still
  suffices z : ∀ {x : c.S.State}, c.site.Marker J x →
      pair (c.showFlag x) (indic (X ⊓ Y)) = 0 ∧ pair (c.showFlag x) (indic (X ⊔ Y)) = 0 from
    ⟨⟨hi,fun hx => (z hx).1⟩,⟨hs,fun hx => (z hx).2⟩⟩
  intro x hx
  have a := pair_supermod (indic X) (indic Y) (c.showFlag x)
  rw [← ind_inf, ← ind_sup] at a
  simp_rw [← pair_comm (c.showFlag x)] at a
  constructor <;> linarith only [hi.nonpos T d hx, hs.nonpos T d hx, a, h.zero hx, k.zero hx]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma basis (T : c.Tensor) (d : Disjoint I J) :
    IsBasisLattice {X | c.Uncolored I J X} where
  top_mem := top
  bot_mem := bot
  supClosed _ h _ k := (inf_sup T d h k).2
  infClosed _ h _ k := (inf_sup T d h k).1

open MeasureTheory

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma factor (h : c.Still I X) (k : ℝ)
    (e : ∀ Z, len (c.S.realize c.slot Z ⊓ X) = len (c.S.realize c.slot Z) * k) :
    c.Uncolored I J X where
  still := h
  zero {x} hx := by
    have hx0 : len x = 0 := hx.len_zero
    have ha : pair (c.showFlag x) (anchor k) = 0 := by
      rw [pair_anchor, c.len_show, hx0, mul_zero, mul_zero]
    rw [← ha, ← integral_layer_pair, ← integral_layer_pair (c.showFlag x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have et := e ⊤
    rw [c.embed.top] at et
    simp only [layer, indic, pair_ind, pair_anchor, len_ind, c.cut_show, e, et,
      mul_comm k]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma flag {z : c.Flag} (h : ∀ t, c.Uncolored I J (cut z t))
    (hx : c.site.Marker J x) : pair z (c.showFlag x) = 0 := by
  rw [← integral_layer_pair]
  have l (t) : layer (fun X => pair (ind X) (c.showFlag x)) z t = 0 := by
    rw [layer, pair_comm, (h t).zero hx, pair_comm, (top (I := I)).zero hx]
    simp
  simp_rw [l]
  exact integral_zero _ _

end Uncolored
end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

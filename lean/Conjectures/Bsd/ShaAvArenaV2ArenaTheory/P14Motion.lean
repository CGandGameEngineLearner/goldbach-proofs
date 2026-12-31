import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P13Cost
import Conjectures.Bsd.ShaFinitenessNumberField.Part075
-- SPDX-License-Identifier: Apache-2.0

/-! Adapted from Conjectures.Bsd.ShaFinitenessNumberField.
The scalar construction below uses precision 9 times scale times P
for the transferred matrix data. The rest of the argument is imported. -/

-- Recenter
section
open scoped OAI.NumberTheory.RFS.BsdFinite
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Recenter.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P118 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]
variable (m : FinEmb d.K d.arena.p)
structure Translation9 (V : d.script.Bop) : Prop where
  ok (σ) : Translate9 w (d.script.emb m σ) (V σ)

namespace Translation9

variable {c w m} {V : d.script.Bop} (h : c.Translation9 w m V)
include h

set_option maxRecDepth 18000 in
lemma pure : V.Pure := fun σ => (h.ok σ).pure

set_option maxRecDepth 18000 in
lemma turn : (c.day m).Turn V :=
  (c.day m).turn (fun σ => (h.ok σ).rat) (h.pure.safe _)
    (fun σ => Op.Supported.mono (h.ok σ).inv_pure
      (Set.singleton_subset_iff.mpr c.l.safe.one_mem))
    (fun σ => (h.ok σ).unit) (fun σ => (h.ok σ).here)

set_option maxRecDepth 18000 in
lemma fixes {x : c.Flag} (hx : ∀ t, c.P.Fresh w.probe (cut x t)) :
    warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) x) = (Board.Eye.iris (c.day m)) x := by
  refine warp_eq fun t => ?_
  rw [(c.day m).cut_iris]
  exact (c.day m).map_trace_le h.turn.valid
    (hx t h.turn.valid.rat h.pure (fun σ => (h.ok σ).onPort))

variable {N}

set_option maxRecDepth 18000 in
lemma motion_offset (fine : u.P ^ (100*A) ≤ N) :
    dist (warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) (c.offset w N))) ((Board.Eye.iris (c.day m)) (c.offset w N)) ≤ c.mist := by
  have cap := c.iris_cap m (c.cap_offset w N)
  have leak (t) : gap (cut (warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) (c.offset w N))) t) (cut ((Board.Eye.iris (c.day m)) (c.offset w N)) (t - 1 / u.L)) ≤ 0 := by
    rw [cut_warp h.turn.bijective]
    apply le_of_eq
    apply gap_of_le
    refine (c.day9 m).qUe h.turn.valid (fun σ => ?_) t
    obtain ⟨Q,_,_,d,k⟩ := (h.ok σ).narrow
    exact ⟨Q,d, fun x y g e => w.band_tilt fine (k x y g e)⟩
  refine le_of_sq_le_sq ?_ (by unfold mist; have := u.L_pos; positivity)
  refine (Arch.dist_sq_of_leakage (by norm_num [Param.r0,Param.C0,r0,C0]) (cap.warp _) cap
    (by simp) (by have := u.L_pos; positivity) leak).trans ?_
  rw [c.day_rate, actSlot_width, mul_zero, zero_add]
  have sq:=scale_pos c.q
  have hp:=u.P_pos
  have hl:=u.L_pos
  rw [mist,div_pow,Real.sq_sqrt (mul_pos sq hp).le,pow_two (u.L^(0.03:ℝ)),← Real.rpow_add hl]
  have e:=u.rbase.slackDivL (mul_pos sq hp).le 1 (0.03+0.03) (2*r0*0.1)
    (by norm_num) (by norm_num[r0,C0])
  rw [u.rbase_L,Real.rpow_one] at e
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [e]

set_option maxRecDepth 18000 in
lemma motion (fine : u.P ^ (100*A) ≤ N)
    {x : c.Flag} (hx : ∀ t, c.P.Fresh w.probe (cut x t)) :
    dist (warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) (cadd x (c.offset w N)))) ((Board.Eye.iris (c.day m)) (cadd x (c.offset w N))) ≤ c.mist := by
  have he : (Board.Eye.iris (c.day m)) (cadd x (c.offset w N)) = cadd ((Board.Eye.iris (c.day m)) x) ((Board.Eye.iris (c.day m)) (c.offset w N)) :=
    (c.day m).Gf (c.fits_racks w N hx) _
  rw [he, warp_cadd, h.fixes hx]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, zero_add]
  exact h.motion_offset fine

end Translation9
end OAI.NumberTheory.RFS.Activation.SceneV
end
end

/-! Adapted from Conjectures.Bsd.ShaFinitenessNumberField.
The scalar construction below uses precision 9 times scale times P
for the transferred matrix data. The rest of the argument is imported. -/

-- Transit9
section
open scoped OAI.NumberTheory.RFS.BsdFinite
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Transit9.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P119 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR

private lemma priceStep9 (b p l : ℝ) (hb : 0 < b) (hp : 0 < p) (hl : 0 < l)
    (large : 1e95 ≤ l) : p * (b * 0.1 * (21 / l ^ 2)) ≤ b * p / l := by
  have he : (0.1 : ℝ) * (21 / l ^ 2) ≤ 1 / l := by
    field_simp
    linarith only [large]
  calc
    _ = b * p * (0.1 * (21 / l ^ 2)) := by ring
    _ ≤ b * p * (1 / l) := mul_le_mul_of_nonneg_left he (mul_pos hb hp).le
    _ = _ := by rw [mul_one_div]

variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q))
variable (m : FinEmb d.K d.arena.p)

def Transit9 (V U G : d.script.Bop) : Prop :=
  ((d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q))))) * (V * U - G * V)).DivAt m (9 * scale c.q * u.P)

set_option maxRecDepth 18000 in
private lemma split : (Board.Eye.see (c.day m)) (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q))))) + (Board.Eye.see (c.day m)) (d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q))))) = 1 := by
  rw [← (c.day m).see_add (Script.valid_mask _) (Script.valid_mask _),
    show (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q))))) + (d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q))))) = 1 from funext fun _ => high_low .., (c.day m).see_one]

variable {c w m} {V U G : d.script.Bop}
variable (v : (c.day m).Turn V) (a : (c.day m).Turn U)
  (b : (c.day m).Turn G) (h : c.Transit9 w m V U G)
include v a b h

set_option maxRecDepth 18000 in
private lemma error_rank :
    len ((Board.Eye.see (c.day m)) V * (Board.Eye.see (c.day m)) U - (Board.Eye.see (c.day m)) G * (Board.Eye.see (c.day m)) V).range ≤ scale c.q * u.P / u.L := by
  let Δ := (Board.Eye.see (c.day m)) V * (Board.Eye.see (c.day m)) U - (Board.Eye.see (c.day m)) G * (Board.Eye.see (c.day m)) V
  have van : (Board.Eye.see (c.day m)) (d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q))))) * Δ = 0 := by
    have r := v.valid.mul a.valid
    have s := b.valid.mul v.valid
    unfold Δ
    rw [← (c.day m).see_mul v.valid a.valid, ← (c.day m).see_mul b.valid v.valid,
      ← (c.day m).see_sub r s, ← (c.day m).see_mul (Script.valid_mask _) (r.sub s)]
    exact (c.day9 m).see_eq_zero ((Script.valid_mask _).mul (r.sub s)) h
  have sub : Δ.range ≤ ((Board.Eye.see (c.day m)) (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q)))))).range := by
    have eq : Δ = (Board.Eye.see (c.day m)) (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q))))) * Δ := by
      calc
        _ = ((Board.Eye.see (c.day m)) (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q))))) + (Board.Eye.see (c.day m)) (d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q)))))) * Δ := by rw [split, one_mul]
        _ = _ := by rw [add_mul, van, add_zero]
    rw [eq, ← Obj.Hom.map_top, Obj.Hom.mul_map]
    exact Obj.Hom.map_le_range ..
  have size : len (c.P.act (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q)))))).range ≤ (actSlot c.q).width * (21 / u.L ^ 2) := by
    change len (c.P.vert (Op.mask _)).range ≤ _
    rw [c.full.rank_vert (Op.pure_mask _) (Op.rat_mask _), c.vol]
    exact mul_le_mul_of_nonneg_left w.high_rank (actSlot c.q).width_pos.le
  refine (len_mono sub).trans (((c.day m).len_range_le (Script.valid_mask _)).trans ?_)
  refine (mul_le_mul_of_nonneg_left size u.P_pos.le).trans ?_
  rw [actSlot_width]
  exact priceStep9 _ _ _ (scale_pos c.q) u.P_pos u.L_pos u.ubL

set_option maxRecDepth 18000 in
lemma Transit9.dist_bound {x : F (c.day m).bar.Cut}
    (hx : InCap (-(2*C0) - r0) (2*C0) x) :
    dist (warp ((Board.Eye.see (c.day m)) G) (warp ((Board.Eye.see (c.day m)) V) x)) (warp ((Board.Eye.see (c.day m)) V) (warp ((Board.Eye.see (c.day m)) U) x)) ≤ c.mist := by
  rw [dist_comm, ← warp_mul v.bijective a.bijective, ← warp_mul b.bijective v.bijective]
  apply le_of_sq_le_sq _ (by unfold mist; have := u.L_pos; positivity)
  refine (dist_sq_warp_le_rank (by norm_num [C0,r0]) hx
    (by exact v.bijective.comp a.bijective) (by exact b.bijective.comp v.bijective)).trans ?_
  refine (mul_le_mul_of_nonneg_left (error_rank v a b h) (by positivity)).trans ?_
  have sq:=scale_pos c.q
  have hp:=u.P_pos
  have hl:=u.L_pos
  rw [mist,div_pow,Real.sq_sqrt (mul_pos sq hp).le,pow_two (u.L^(0.03:ℝ)),← Real.rpow_add hl]
  simpa only [u.rbase_L,Real.rpow_one] using u.rbase.slackDivL (mul_pos sq hp).le 1
    (0.03+0.03) (2*(2*C0 - (-(2*C0) - r0))^2) (by norm_num) (by norm_num[C0,r0])

end OAI.NumberTheory.RFS.Activation.SceneV
end
end

/-! Adapted from Conjectures.Bsd.ShaFinitenessNumberField.
The scalar construction below uses precision 9 times scale times P
for the transferred matrix data. The rest of the argument is imported. -/

-- Splice9
section
open scoped OAI.NumberTheory.RFS.BsdFinite
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Splice9.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P119 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

variable (J : ArchKitV d.arena) (s : SwitchV d.arena c.M)
variable (m : FinEmb d.K d.arena.p)

def Splice9 (T X : d.script.Bop) : Prop :=
  ∃ V U G, c.Translation9 w m V ∧ c.Leg w J s m T U ∧
    c.Leg w J s m X G ∧ c.Transit9 w m V U G

variable {c w J s m} {T U X : d.script.Bop}

namespace Primer

variable {N}  {Y Z : c.Flag} (h : c.Primer w J N Y Z)
include h

set_option maxRecDepth 18000 in
lemma splice9 (fine : u.P ^ (100*A) ≤ N) (sp : c.Splice9 w J s m T X) :
    dist ((Board.Eye.iris (c.day m)) (c.printFlag N T Z)) ((Board.Eye.iris (c.day m)) (c.printFlag N X Z)) ≤ 5 * c.mist := by
  obtain ⟨V,U,G,v,p,q,transit⟩ := sp
  have fa := p.start.fresh h.fresh_work
  have fb := q.start.fresh h.fresh_work
  let a := (Board.Eye.iris (c.day m)) (cadd (c.printFlag N T Z) (c.offset w N))
  let b := (Board.Eye.iris (c.day m)) (cadd (c.printFlag N X Z) (c.offset w N))
  have ca : InCap (-(2*C0) - r0) (2*C0) a := by
    apply c.iris_cap m
    rw [← p.start.unwarp_load N]
    exact h.cap_load.unwarp _
  have reach : dist (warp ((Board.Eye.see (c.day m)) G) (warp ((Board.Eye.see (c.day m)) V) a)) ((Board.Eye.iris (c.day m)) (c.load w N Z)) ≤ 3 * c.mist := by
    refine (dist_triangle4 _ (warp ((Board.Eye.see (c.day m)) V) (warp ((Board.Eye.see (c.day m)) U) a)) (warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) (c.load w N Z))) _).trans ?_
    rw [dist_warp ((Board.Eye.see (c.day m)) V)]
    exact (add_le_add (add_le_add (transit.dist_bound v.turn p.turn q.turn ca)
      (h.leg p)) (v.motion fine h.fresh_work)).trans_eq (by ring)
  refine (c.iris_cancel w N m fa fb).ge.trans ?_
  refine (dist_triangle_left a b (warp ((Board.Eye.see (c.day m)) V) a)).trans ?_
  have near : dist (warp ((Board.Eye.see (c.day m)) V) a) b ≤ 3 * c.mist + c.mist := by
    rw [← dist_warp ((Board.Eye.see (c.day m)) G)]
    exact (dist_triangle_right _ _ _).trans (add_le_add reach (h.leg q))
  exact (add_le_add (v.motion fine fa) near).trans_eq (by ring)

end Primer
end OAI.NumberTheory.RFS.Activation.SceneV
end
end
-- Filler
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Filler.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

namespace OAI.NumberTheory.RFS.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Op

variable {u : ParamV} {D : ActDataV u} {s : ℝ}
  {W : WorkshopV D s} {M : Type} {l : LayoutV u M}
  {J : ArchKitV D.arena} {S : SwitchV D.arena M} {X : D.script.R}

set_option maxRecDepth 15000 in
private lemma diagV {x y : D.S} {g} (h : (1 : D.script.R).coeff x y g ≠ 0) : x = y := by
  rw [coeff_one] at h
  split at h
  · exact (‹_ ∧ _›).1
  · contradiction

set_option maxRecDepth 15000 in
lemma Translate9.one {v : FinEmb D.K D.arena.p} : Translate9 W v 1 := by
  have k := (show (1 : D.script.R).Good D.n from good_one).local v
  refine ⟨⟨.one,pure_one,rat_one,isUnit_one⟩, by simp, ⟨k,by simpa using k⟩,
    1,k,pure_one, by simp, ?_⟩
  intro x y g e
  rw [diagV e]
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start D.n) D.S) W.probe) y) _).use ?_; rintro ⟨⟨⟨⟨_,n⟩,U⟩,pr⟩,y⟩)
  exact Nat.le_add_right ..

end OAI.NumberTheory.RFS.Jets
end

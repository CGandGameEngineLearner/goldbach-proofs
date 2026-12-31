import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part074
-- SPDX-License-Identifier: Apache-2.0

-- Transit
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Transit.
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

namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)
variable (w : WorkshopVBc d (scale c.q))
variable (m : FinEmb d.K d.arena.p)



def Transit (V U G : d.script.Bop) : Prop :=
  ((d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q))))) * (V * U - G * V)).DivAt m (10 * scale c.q * u.P)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma split : (Board.Eye.see (c.day m)) (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q))))) + (Board.Eye.see (c.day m)) (d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q))))) = 1 := by
  rw [← (c.day m).see_add (Script.valid_mask _) (Script.valid_mask _),
    show (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q))))) + (d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q))))) = 1 from funext fun _ => high_low .., (c.day m).see_one]

variable {c w m} {V U G : d.script.Bop}
variable (v : (c.day m).Turn V) (a : (c.day m).Turn U)
  (b : (c.day m).Turn G) (h : c.Transit w m V U G)
include v a b h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma error_rank :
    len ((Board.Eye.see (c.day m)) V * (Board.Eye.see (c.day m)) U - (Board.Eye.see (c.day m)) G * (Board.Eye.see (c.day m)) V).range ≤ scale c.q * u.P / u.L := by
  let Δ := (Board.Eye.see (c.day m)) V * (Board.Eye.see (c.day m)) U - (Board.Eye.see (c.day m)) G * (Board.Eye.see (c.day m)) V
  have van : (Board.Eye.see (c.day m)) (d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q))))) * Δ = 0 := by
    have r := v.valid.mul a.valid
    have s := b.valid.mul v.valid
    unfold Δ
    rw [← (c.day m).see_mul v.valid a.valid, ← (c.day m).see_mul b.valid v.valid,
      ← (c.day m).see_sub r s, ← (c.day m).see_mul (Script.valid_mask _) (r.sub s)]
    exact (c.day m).see_eq_zero ((Script.valid_mask _).mul (r.sub s)) h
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
  refine (mul_le_mul_of_nonneg_left size u.P_posBc.le).trans ?_
  rw [actSlot_width]
  have := u.P_posBc
  have := u.L_posBc
  have := scale_pos c.q
  field_simp
  nlinarith [u.ubPBc,u.ubLBc,u.P_posBc,u.L_posBc,scale_pos c.q]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma Transit.dist_bound {x : F (c.day m).bar.Cut}
    (hx : InCap (-(2*C0Bc) - r0Bc) (2*C0Bc) x) :
    dist (warp ((Board.Eye.see (c.day m)) G) (warp ((Board.Eye.see (c.day m)) V) x)) (warp ((Board.Eye.see (c.day m)) V) (warp ((Board.Eye.see (c.day m)) U) x)) ≤ c.mist := by
  rw [dist_comm, ← warp_mul v.bijective a.bijective, ← warp_mul b.bijective v.bijective]
  apply le_of_sq_le_sq _ (by unfold mist; have := u.L_posBc; positivity)
  refine (dist_sq_warp_le_rank (by norm_num [C0Bc,r0Bc]) hx
    (by exact v.bijective.comp a.bijective) (by exact b.bijective.comp v.bijective)).trans ?_
  refine (mul_le_mul_of_nonneg_left (error_rank v a b h) (by positivity)).trans ?_
  have sq:=scale_pos c.q
  have hp:=u.P_posBc
  have hl:=u.L_posBc
  rw [mist,div_pow,Real.sq_sqrt (mul_pos sq hp).le,pow_two (u.L^(0.03:ℝ)),← Real.rpow_add hl]
  simpa only [u.rbase_LBc,Real.rpow_one] using u.rbaseBc.slackDivL (mul_pos sq hp).le 1
    (0.03+0.03) (2*(2*C0Bc - (-(2*C0Bc) - r0Bc))^2) (by norm_num) (by norm_num[C0Bc,r0Bc])

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

-- Splice
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Splice.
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

namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)
variable (w : WorkshopVBc d (scale c.q)) (N : ℕ) [NeZero N]

variable (J : ArchKitVBc d.arena) (s : SwitchV d.arena c.M)
variable (m : FinEmb d.K d.arena.p)


structure Leg (T U : d.script.Bop) : Prop where
  start : c.Operator w T
  path (σ) : CloseVBc w J c.l s (T σ) (U σ)
  here (σ) : At (d.script.emb m σ) (U σ)

def Splice (T X : d.script.Bop) : Prop :=
  ∃ V U G, c.Translation w m V ∧ c.Leg w J s m T U ∧
    c.Leg w J s m X G ∧ c.Transit w m V U G

variable {c w J s m} {T U X : d.script.Bop}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma Leg.turn (p : c.Leg w J s m T U) : (c.day m).Turn U :=
  (c.day m).qw7 (fun σ => (p.path σ).finalEligible) p.here

namespace Primer

variable {N}  {Y Z : c.Flag} (h : c.Primer w J N Y Z)
include h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma leg (p : c.Leg w J s m T U) :
    dist (warp ((Board.Eye.see (c.day m)) U) ((Board.Eye.iris (c.day m)) (cadd (c.printFlag N T Z) (c.offset w N)))) ((Board.Eye.iris (c.day m)) (c.load w N Z)) ≤ c.mist := by
  have bu := c.full.uT (fun σ => (p.path σ).finalEligible)
  rw [← p.start.unwarp_load N, ← dist_unwarp ((Board.Eye.see (c.day m)) U), unwarp_warp,
    ← (c.day m).iris_unwarp p.turn.valid bu p.turn.bijective]
  refine le_of_sq_le_sq ((c.day m).dist_sq .. |>.trans ?_) (by have := u.L_posBc; unfold mist; positivity)
  change u.P * _ ≤ _
  refine (mul_le_mul_of_nonneg_left
    (dist_sq_cap (h.cap_load.unwarp _) (h.cap_load.unwarp _)) u.P_posBc.le).trans ?_
  rw [d1_eq_of_len_eq (by simp)]
  have k := h.path_load p.start.rat p.path
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left k (by norm_num)) (by norm_num[C0Bc,r0Bc])) u.P_posBc.le).trans ?_
  have sq:=scale_pos c.q
  have hp:=u.P_posBc
  have hl:=u.L_posBc
  rw [mist,div_pow,Real.sq_sqrt (mul_pos sq hp).le,pow_two (u.L^(0.03:ℝ)),← Real.rpow_add hl]
  have t:u.L^(0.03+0.03:ℝ)≤u.P:=(Real.rpow_le_rpow_of_exponent_le u.L0Bc
    (show (0.03+0.03:ℝ)≤1 by norm_num)).trans ((Real.rpow_one _).le.trans u.LPBc)
  refine le_trans ?_ (div_le_div_of_nonneg_left (mul_pos sq hp).le (by positivity) t)
  field_simp
  ring_nf
  have e:=u.coefPBc (i:=1) (j:=A*2) (c:=8*C0Bc+2*r0Bc) (by norm_num[A]) (by norm_num[C0Bc,r0Bc])
  rw [pow_one] at e
  linarith only [e]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma splice (fine : u.P ^ (100*A) ≤ N) (sp : c.Splice w J s m T X) :
    dist ((Board.Eye.iris (c.day m)) (c.printFlag N T Z)) ((Board.Eye.iris (c.day m)) (c.printFlag N X Z)) ≤ 5 * c.mist := by
  obtain ⟨V,U,G,v,p,q,transit⟩ := sp
  have fa := p.start.fresh h.fresh_work
  have fb := q.start.fresh h.fresh_work
  let a := (Board.Eye.iris (c.day m)) (cadd (c.printFlag N T Z) (c.offset w N))
  let b := (Board.Eye.iris (c.day m)) (cadd (c.printFlag N X Z) (c.offset w N))
  have ca : InCap (-(2*C0Bc) - r0Bc) (2*C0Bc) a := by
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
end OAI.NumberTheory.RFS.Activation.SceneVBc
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

variable {u : ParamV} {D : ActDataVBc u} {s : ℝ}
  {W : WorkshopVBc D s} {M : Type} {l : LayoutVBc u M}
  {J : ArchKitVBc D.arena} {S : SwitchV D.arena M} {X : D.script.R}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma OnPort.triVBc (h : OnPort W.pool X) : TriVBc W X := by
  obtain ⟨_,rfl⟩ := h
  intro x y g k
  exact (congrArg _ (diag_inflate W.orth.symm k)).le

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma TriVBc.one : TriVBc W 1 := OnPort.one.triVBc

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma diagV {x y : D.S} {g} (h : (1 : D.script.R).coeff x y g ≠ 0) : x = y := by
  rw [coeff_one] at h
  split at h
  · exact (‹_ ∧ _›).1
  · contradiction

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma TotalVBc.one : TotalVBc W 1 := by
  intro x y g k
  rw [diagV k]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma OverflowVBc.zero : OverflowVBc W 0 := by
  intro x y g k
  exact (k (coeff_zero ..)).elim

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma StepVBc.refl : StepVBc W J l S X X := by
  right
  exact ⟨1,.one,pure_one,rat_one,.one,.one,by simpa using OverflowVBc.zero⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma CloseVBc.refl (h : Eligible D.n l.safe X) (t : TriVBc W X) :
    CloseVBc W J l S X X :=
  ⟨h, fun _ => X, rfl,rfl, fun _ => ⟨h,t⟩, fun _ _ => .refl⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma TranslateVBc.one {v : FinEmb D.K D.arena.p} : TranslateVBc W v 1 := by
  have k := (show (1 : D.script.R).Good D.n from good_one).local v
  refine ⟨⟨.one,pure_one,rat_one,isUnit_one⟩, by simp, ⟨k,by simpa using k⟩,
    1,k,pure_one, by simp, ?_⟩
  intro x y g e
  rw [diagV e]
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start D.n) D.S) W.probe) y) _).use ?_; rintro ⟨⟨⟨⟨_,n⟩,U⟩,pr⟩,y⟩)
  exact Nat.le_add_right ..

end OAI.NumberTheory.RFS.Jets
end

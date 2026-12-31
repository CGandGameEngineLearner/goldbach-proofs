import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part099
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part100
-- SPDX-License-Identifier: Apache-2.0

-- PairBridge
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.PairBridge.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P117 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.WorkshopVBc
open OAI.NumberTheory.RankCircuits NSA Pas Growth

open EC
variable {u : ParamV} {M : Type} {D : ActDataVBc u} {s : ℝ}
    (W : WorkshopVBc D s) (F : Raw.Factory D.arena)
    (l : LayoutVBc u M) (S : SwitchV D.arena M) (i : u.IndexBc)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
private lemma low_mem (x : D.S) :
    x ∈ Y8 W.probe (band D.n s) ↔ band D.n s ≤ hval (W.probe x) := by
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start D.n) D.S) W.probe) x) _).use ?_; rintro ⟨⟨⟨⟨_,n⟩,U⟩,pr⟩,x⟩); rfl

private abbrev bottom : D.script.R := Op.mask (Y8 W.probe (band D.n s))

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
private lemma bottom_absorb {X} (h : TriVBc W X) :
    W.bottom * X * W.bottom = W.bottom * X := by
  apply Op.ext
  intro x y g
  rw [bottom, Op.coeff_mul_mask, Op.coeff_mask_mul]
  simp only [low_mem]
  split
  · rfl
  next hy =>
    split
    next hx => exact (of_not_not (fun h' => hy (hx.trans (h _ _ _ h')))).symm
    rfl

variable (v : FinEmb D.K D.arena.p)

private structure Aligned (Y Z : D.script.R) : Prop where
  left : o5 v Y
  right : o5 v Z
  tri : TriVBc W Z
  error : (W.bottom * (W.shift * Y - Z * W.shift)).DivAt D.n v (10*s*u.P)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
private lemma aligned_fixed {X} (h : o5 v X) (t : TriVBc W X)
    (c : Commute W.shift X) : W.Aligned v X X :=
  ⟨h, h, t, by rw [c.eq, sub_self, mul_zero]; exact Op.divAt_zero⟩

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
private lemma expand {R : Type} [Ring R] (b V Y Y' Z Z' : R) (h : b*Z*b = b*Z) :
    b * (V * (Y*Y') - Z*Z' * V) =
      b * (V*Y - Z*V) * Y' + b * Z * (b * (V*Y' - Z'*V)) := by
  rw [← mul_assoc (b*Z), h]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
private lemma Aligned.mul {W : WorkshopVBc D s} {v : FinEmb D.K D.arena.p} {Y Z Y' Z'}
    (h : W.Aligned v Y Z) (k : W.Aligned v Y' Z') :
    W.Aligned v (Y * Y') (Z * Z') := by
  refine ⟨h.left.mul k.left, h.right.mul k.right, h.tri.mul k.tri, ?_⟩
  rw [expand W.bottom W.shift Y Y' Z Z' (W.bottom_absorb h.tri)]
  exact (h.error.mul_right k.left.2.1.integral).add (k.error.mul_left
    (((Op.integral_mask _).integralAt v).mul h.right.2.1.integral))

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
private lemma aligned_raw (σ : D.script.Br) (t) (ht : S.Hit v σ t) :
    ∃ a b, W.Aligned (D.script.emb v σ)
      (W.raw F i (S.z i σ) a) (W.raw F i (F.torBc i (t i)) b) := by
  have hp := F.site_zBc S i σ
  have hq := F.site_tBc i (t i)
  obtain ⟨a,b,ha,hb,h⟩ := (F.table i).pair_pathBc S i rfl ht
  refine ⟨a,b,W.raw_robust F hp ha,W.raw_robust F hq hb,W.raw_tri _ _ _ hq, ?_⟩
  rw [shift, W.probe_both i, raw_mount, raw_mount, ← map_mul, ← map_mul, ← map_sub]
  refine W.divAt_decay _ (fun x y g hne => ?_)
  rw [bottom, Op.coeff_mask_mul] at hne ⊢
  split at hne
  case isFalse => exact (hne rfl).elim
  next hx =>
    rw [ite_eq_left hx, IG hne, both_apply, both_apply]
    refine ⟨_, (W.low_mem x).mp hx, ?_⟩
    have hj := W.late i h
    generalize W.station i x = sx
    generalize W.station i y = sy
    generalize W.probe x = px
    generalize W.probe y = py
    (revert hj; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) (idxFin (I:=WheelIdx D s i))) sx) sy) px) py) _).use ?_; rintro ⟨⟨⟨⟨⟨⟨_,n⟩,ft⟩,sx⟩,sy⟩,px⟩,py⟩ hj)
    exact Workshop.qkb (translate (D.arena.p.val : D.K) (kStdVBc u n s))
     ((F.table i).forward (S.z i σ) a (jStdVBc u n s i) (kStdVBc u n s))
     ((F.table i).forward (F.torBc i (t i)) b (jStdVBc u n s i) (kStdVBc u n s)) (sx,px) (sy,py)
     (fun z => ‖(D.script.emb v σ) z‖ ≤ (D.arena.p.val:ℝ)⁻¹^px.val)
     (hj _ _ _) ft

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
private lemma aligned_ride (σ : D.script.Br)
    {P Q : u.IndexBc → D.arena.Zone} {a b : F.PathsBc}
    (h : ∀ i, W.Aligned v (W.raw F i (P i) (a i)) (W.raw F i (Q i) (b i))) :
    W.Aligned v (W.ride F l S σ P a) (W.ride F l S σ Q b) := by
  unfold ride
  induction wheelVBc u with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact W.aligned_fixed v (Pm ..) (TriVBc.gate _) (qXI _)
  | cons i _ ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc,
      mul_assoc (W.term F l S i (Q i) _)]
    refine Aligned.mul ?_ ih
    unfold term
    refine Aligned.mul (Aligned.mul ?_ (h i)) ?_
    · exact W.aligned_fixed v (W.bend_robust l S i v).inverse (W.bend_inv_tri l S i)
        (W.probe_bend_inv ..)
    · exact W.aligned_fixed v (W.bend_robust l S i v) (W.bend_tri l S i) (W.probe_bend ..)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma bridge (σ : D.script.Br) (t) (ht : S.Hit v σ t) :
    PBridgeVBc W F.arch l S (W.hub F l S σ) (D.script.emb v σ) σ t := by
  choose a b hab using fun i => W.aligned_raw F S i v σ t ht
  have r := W.aligned_ride F l S (D.script.emb v σ) σ hab
  have hp i := F.site_zBc S i σ
  have hq i := F.site_tBc i (t i)
  exact ⟨_, _, _, _, W.endpoint F l S σ t, W.center_at F l S σ _ hq _,
    W.close F l S σ _ hp a, r.left.2,
    W.close F l S σ _ hq b, r.right.2, W.shift_translate _, r.error⟩

end OAI.NumberTheory.RFS.Jets.WorkshopVBc
end
end

import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part097
-- SPDX-License-Identifier: Apache-2.0

-- Drag
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Drag.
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

namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

namespace WorkshopVBc

variable {u : ParamV} {M : Type} {D : ActDataVBc u} {s : ℝ}
    (W : WorkshopVBc D s) (F : Raw.Factory D.arena) (J : ArchKitVBc D.arena)
    (l : LayoutVBc u M) (S : SwitchV D.arena M)

def drag (i : u.IndexBc) (t : u.ΓBc) : D.script.R :=
  W.term F l S i (F.torBc i t) (F.quietBc i) * Op.gate (l.shift (fun m => -(S.β i m • t)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1600000 in
lemma shift_term (i P a f) : Commute (Op.gate (l.shift f)) (W.term F l S i P a) :=
  let h := W.shift_bend l S i f
  ((LJ h).mul_right ((W.raw_pure ..).commute _).symm).mul_right h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1600000 in
private lemma shift_sum (f : u.IndexBc → M → u.ΓBc) :
    (Op.gate (l.shift (fun m => -(∑ i, f i m))) : D.script.R) =
      run (wheelVBc u) (fun i => Op.gate (l.shift (fun m => -(f i m)))) := by
  have h : (wheelVBc u).toFinset = Finset.univ := by ext i; cases i <;> simp [wheelVBc]
  rw [← h]
  clear h
  have nd := wheel_ndVBc u
  generalize wheelVBc u = L at nd ⊢
  induction L with
  | nil => simp; change Op.gate (l.shift 0) = _; simp
  | cons i L ih =>
    rw [List.nodup_cons] at nd
    rw [List.toFinset_cons,pD,← ih nd.2, ← Op.gate_mul, ← l.shift_add]
    refine congrArg (Op.gate ∘ l.shift) (funext fun m => ?_)
    rw [Finset.sum_insert (by simpa using nd.1),neg_add]; rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1600000 in
lemma final_drag (σ) (t : u.IndexBc → u.ΓBc) :
    W.ride F l S σ (fun i => F.torBc i (t i)) F.quietBc *
      Op.gate (permVBc D l σ) *
      Op.gate (l.shift (fun m => -(∑ i, S.β i m • t i))) =
        run (wheelVBc u) (fun i => W.drag F l S i (t i)) := by
  unfold ride drag
  rw [mul_assoc _ (Op.gate ((permVBc D l σ)⁻¹)), ← Op.gate_mul, inv_mul_cancel, Op.gate_one, mul_one,
    shift_sum (f := fun i m => S.β i m • t i),Zm (wheel_ndVBc u)]
  · rfl
  exact fun _ _ _ => W.shift_term ..

private abbrev FOp (D : ActDataVBc u) (s : ℝ) :=
  HMatrix (StationVBc u D.n s none) (StationVBc u D.n s none) D.K

private def FM (c : ℝ) (B : FOp D s) : Prop :=
  (by refine Pin21.pred (adB1 (adB1 start D.n) B) ?_; exact (fun ρ => Raw.Scaling (jStdVBc u ρ.1.2 s none * c) ρ.2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1600000 in
private lemma fm_side {c B} (hb : FM (D := D) (s := s) c B) :
    Plain D.n W.pool (mount D.script (W.station none) B) ∧
      W.turn l S none (mount D.script (W.station none) B) =
        mount D.script (W.station none) B := by
  have hc : Grow 2 ((u.jBc D.n s none : (fixed ℝ)) * std c) (D.n : (fixed ℝ)) := by simpa only [mul_one] using (W.js none).bdd.mul (trop_std c).1
  have hp : Plain D.n (W.station none) (mount D.script (W.station none) B) := by
    refine mount_plain (D:=D) (B:=B) (p:=W.station none) ?_ ?_ hc
    · (revert hb; refine (askSt (adB1 (adB1 start D.n) B) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨⟨_,n⟩,B⟩ hb); exact Conjectures.Bsd.WorldIndexBc.tag (K:=D.K) hb.tag
    · (revert hb; refine (askSt (adB1 (adB1 start D.n) B) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨⟨_,n⟩,B⟩ hb); exact Workshop.qGj B hb.unit
  refine ⟨⟨hp.onPort.larger,hp.pure,hp.rat,hp.unit⟩,
    W.turn_fixed l S none (c9 (D:=D.script) (p:=W.station none) (X:=B)) (fun x y _ h => ?_)⟩
  rw [IG h] at h
  (revert hb h; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) B) D.S) (W.station none)) x) y) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨⟨⟨⟨⟨⟨_,n⟩,B⟩,U⟩,st⟩,x⟩,y⟩ hb h)
  exact congrArg Prod.fst (by_contra fun ne => h (hb.diag ne))

private def FMat (t : u.ΓBc) : FOp D s :=
  (by refine (imB1 (adB1 start D.n) _).pick ?_; exact (fun ρ => J.tor (u.lvlBc none) (jStdVBc u ρ.2 s none) t))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1600000 in
lemma drag_distinguished (t : u.ΓBc) :
    ∃ P Q, Plain D.n W.pool P ∧ Plain D.n W.pool Q ∧
      W.drag F l S none t = P * (Op.gate (l.shift (fun m => -(S.β none m • t))) *
        W.testF F.arch l (S.β none) t) * Q := by
  obtain ⟨c,h⟩ := (F.calibrated none).tor (Arch.fek_fitsVBc u W.pos).1
  obtain ⟨L,R,hL,hR,h⟩ :
      ∃ L R : FOp D s, FM c L ∧ FM c R ∧
        shaft F none (F.torBc none t) = L * FMat F.arch t * R := by
    have hj := W.late none h
    revert hj
    refine (askSt (adB1 (adB1 start D.n) (idxFin (I:=StationVBc u D.n s none))) _).use ?_
    dsimp only [askSt,imB1]
    rintro ⟨⟨_,n⟩,fin⟩ hj
    have eqfin := Subsingleton.elim fin (inferInstance : Fintype (RelayVBc u n s none))
    cases eqfin
    exact hj t
  obtain ⟨sl,tl⟩ := fm_side W l S hL
  obtain ⟨sr,tr⟩ := fm_side W l S hR
  refine ⟨_,_,sl,sr,?_⟩
  rw [drag, ← (W.shift_term ..).eq,(sl.pure.commute _).left_comm, mul_assoc]
  congr 1
  rw [← tl, ← tr, ← W.turn_testF _ l S t, ← turn_raw, ← map_mul, ← map_mul]
  rw [show (W.frameF F.arch t).raw =
    mount D.script (W.station none) (FMat F.arch t) by
      rw [I6]; change Op.inflate _ (ArchKitVBc.torOp ..) = _
      refine congrArg (Op.inflate _) ?_
      (refine (askSt (adB1 start D.n) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨_,n⟩); rfl,
    W.raw_center F none (F.site_tBc none t), h,map_mul,map_mul (mount ..)]

end WorkshopVBc
end OAI.NumberTheory.RFS.Jets
end
end

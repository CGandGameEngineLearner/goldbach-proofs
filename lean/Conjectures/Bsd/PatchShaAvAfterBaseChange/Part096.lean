import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part095
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part023
-- SPDX-License-Identifier: Apache-2.0

-- Drive
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Drive.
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

open OAI.NumberTheory.RankCircuits EC NSA Pas Classical

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma wheel_ndVBc (u : ParamV) : (wheelVBc u).Nodup := by
  rw [wheelVBc, List.nodup_cons]
  exact ⟨by simp, (List.nodup_finRange _).map (by simp [Function.Injective])⟩

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma wheel_lengthVBc (u : ParamV) : (wheelVBc u).length = u.capBc+1 := by simp [wheelVBc]

variable {u : ParamV} {M : Type} {D : ActDataVBc u} {s : ℝ}

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma shift_commuteVBc (l : LayoutVBc u M) (f g) : Commute (l.shift f) (l.shift g) := by
  rw [Commute,SemiconjBy,← l.shift_add,← l.shift_add,add_comm]

namespace WorkshopVBc

variable (W : WorkshopVBc D s) (F : Raw.Factory D.arena) (l : LayoutVBc u M) (S : SwitchV D.arena M)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma bend_bend (i j) : Commute (W.bend l S i) (W.bend l S j) := by
  rw [Commute, SemiconjBy]
  simp only [bend,twistVBc,Op.IJ,Op.TM]
  apply congrArg Op.control
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start D.S) D.n) (W.station i)) (W.station j)) _).use ?_; rintro ⟨⟨⟨⟨_,U⟩,n⟩,st⟩,pr⟩)
  funext
  simp only [Function.comp_apply, Conjectures.Bsd.ShaAvArenaV2.SwitchV.scalarGatesBc,gatesVBc]
  exact (shift_commuteVBc l _ _).eq

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma shift_bend (i) (f : M → u.ΓBc) : Commute (Op.gate (l.shift f)) (W.bend l S i) := by
  rw [Commute, SemiconjBy, ← Op.LF]
  simp only [bend,twistVBc,Op.IJ,Op.TM]
  apply congrArg Op.control
  (refine (askSt (adB1 (adB1 (adB1 start D.S) D.n) (W.station i)) _).use ?_; rintro ⟨⟨⟨_,U⟩,n⟩,st⟩)
  funext
  simp only [Function.comp_apply, Conjectures.Bsd.ShaAvArenaV2.SwitchV.scalarGatesBc,gatesVBc]
  exact (shift_commuteVBc l _ _).eq

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma bend_station (i) : OnPort (W.station i) (W.bend l S i) := ⟨_,rfl⟩

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma raw_bend {i j} (hne : i ≠ j) (P a) :
    Commute (W.raw F i P a) (W.bend l S j) :=
  (W.raw_on ..).commute (W.raw_pure ..) (W.bend_station ..) (W.orth_both hne.symm).symm

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma bend_term {i j} (hne : i ≠ j) (P a) :
    Commute (W.bend l S i) (W.term F l S j P a) :=
  let h := W.bend_bend l S i j
  ((LJ h).mul_right (W.raw_bend F l S hne.symm P a).symm).mul_right h

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma center_term {i j} (hne : i ≠ j) {P} (hp : (F.table i).Site P) (Q a) :
    Commute (W.term F l S i P (F.quietBc i)) (W.term F l S j Q a) :=
  let h := W.bend_term F l S hne Q a
  let k := W.raw_bend F l S hne P (F.quietBc i)
  let g := (W.raw_station F i hp).commute (W.raw_pure ..) (W.raw_on F j Q a) (W.orth_both hne)
  ((qKo h).mul_left (((LJ k).mul_right g).mul_right k)).mul_left h

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma term_supported (i P a) : (W.term F l S i P a).Supported l.safe := by
  have h : (W.bend l S i).Supported l.safe := by
    rw [bend_eq]
    apply Arch.FrameVBc.bend_supported
    intro
    simp only [Conjectures.Bsd.ShaAvArenaV2.SwitchV.scalarGatesBc,gatesVBc]
    exact l.mark_shift _
  exact (h.inverse.mul_subgroup ((W.raw_pure ..).supported_subgroup l.safe)).mul_subgroup h

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
private lemma eligible_of {safe : Subgroup Gate} {X : D.script.R} (hs : X.Supported safe)
    {L R C : D.script.R} (hl : TwoWay D.n L) (hr : TwoWay D.n R)
    (hc : C.Rat D.n) (hp : C.Pure) (hu : IsUnit C) (e : X = L*C*R) :
    Eligible D.n safe X :=
  ⟨e.symm ▸ (hl.1.mul hu).mul hr.1, e.symm ▸ (hl.2.1.mul hc).mul hr.2.1,
    hs,hs.inverse, _,_,_,hl,hr,hc,hp,hu,e⟩

variable {P : u.IndexBc → D.arena.Zone} (hP : ∀ i, (F.table i).Site (P i))
include hP

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma eligible (σ) (a) : Eligible D.n l.safe (W.ride F l S σ P a) := by
  let π := (permVBc D l σ)⁻¹
  let U := wheelVBc u
  have hπ : π ∈ l.safe := by
    apply l.safe.inv_mem
    unfold permVBc
    split
    · exact l.mark_perm _
    · exact l.mark_dummyGate
  have hs : (W.ride F l S σ P a).Supported l.safe :=
    (s9 (p := fun x : D.script.R => x.Supported l.safe)
      (Op.pure_one.supported_subgroup l.safe)
      Op.Supported.mul_subgroup
      (fun i => W.term_supported F l S i (P i) (a i))).mul_subgroup
      ((Op.supported_gate π).mono (Set.singleton_subset_iff.mpr hπ))
  let left i := Ring.inverse (W.bend l S i)
  let center i := W.raw F i (P i) (a i)
  have hL : TwoWay D.n (run U left) := by
    refine s9 TwoWay.one TwoWay.mul (fun i => ?_)
    unfold left; rw [bend_eq,Arch.FrameVBc.bend_inverse]
    exact Arch.FrameVBc.bend_twoWay ..
  have hR : TwoWay D.n (run U (W.bend l S)) := by
    refine s9 TwoWay.one TwoWay.mul (fun i => ?_)
    rw [bend_eq]
    exact Arch.FrameVBc.bend_twoWay ..
  refine eligible_of hs hL (hR.mul (TwoWay.gate π)) (C := run U center) ?_ ?_ ?_ ?_
  · exact s9 Op.rat_one Op.Rat.mul (fun i => W.raw_rat F i (hP i) (a i))
  · exact s9 Op.pure_one Op.Pure.mul (fun i => W.raw_pure ..)
  · exact s9 isUnit_one IsUnit.mul (fun i => W.raw_unit F i _ (hP i))
  rw [← mul_assoc, ← Zm (wheel_ndVBc u), ← Zm (wheel_ndVBc u)]
  · rfl
  · exact fun _ _ h => (LJ (W.bend_bend ..)).mul_right (W.raw_bend F l S h.symm _ _).symm
  · exact fun _ _ h => LJ (W.raw_bend F l S h _ _)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma onPool (σ) : OnPort W.pool (W.ride F l S σ P F.quietBc) := by
  refine OnPort.mul (s9 OnPort.one OnPort.mul (fun i => ?_)) (OnPort.gate _)
  apply OnPort.larger (q' := PoolVBc.port _ _ _ i)
  rw [term,bend_inv]
  refine (OnPort.mul ⟨_,rfl⟩ (W.raw_station F i (hP i))).mul (W.bend_station ..)

omit hP

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma idle (σ) (hz : ∀ i, S.z i σ = 0) :
    W.hub F l S σ = Op.gate ((permVBc D l σ)⁻¹) := by
  simp [hub,ride,hz,term_zero]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma clears (σ) :
    Clears D.n (s * u.X^39) (W.hub F l S σ) := by
  let f i := W.term F l S i (S.z i σ) (F.quietBc i)
  have k (L : List (Fin u.capBc)) :
      Clears D.n (L.length * (s / u.capBc)) (run (L.map some) f) := by
    induction L with
    | nil => simpa using (Clears.free Op.good_one (Op.cost_one _) :
        Clears D.n _ (1 : D.script.R))
    | cons i L ih =>
      rw [List.map_cons,pD,List.length_cons,Nat.cast_add,Nat.cast_one, add_comm,add_mul,one_mul]
      exact (W.term_clears F l S (some i) σ).mul ih
  change Clears _ _ (run (_ :: _) f * _)
  rw [pD]
  apply (((W.term_clears F l S none σ).mul (k (List.finRange _))).mul
    (Clears.free (Op.good_gate _) (Op.cost_gate ..))).mono
  rw [shareVBc,List.length_finRange]
  exact total_chargeBc W.pos

end WorkshopVBc
end OAI.NumberTheory.RFS.Jets
end
end

-- Turn
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Turn.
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
open OAI.NumberTheory.RankCircuits EC NSA Pas Classical

variable {u : ParamV} {M : Type} {D : ActDataVBc u} {s : ℝ}

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
private lemma shift_control {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {X : Op S K G} (hp : X.Pure)
    {a b : Arr (S) (fixed G)} (h : ∀ i j g, X.coeff i j g ≠ 0 → a j = b i) :
    X * Op.control a = Op.control b * X := by
  apply Op.ext
  intro i j g
  rw [Op.Cb, Op.GS]
  by_cases e : a j = b i
  · rw [e]
    by_cases f : g = b i
    · simp [f]
    rw [Op.pure_iff.mp hp _ _ _ (by simpa [mul_inv_eq_one] using f),
      Op.pure_iff.mp hp _ _ _ (by simpa [inv_mul_eq_one] using Ne.symm f)]
  · have hx g : X.coeff i j g = 0 := by_contra (fun ne => e (h i j g ne))
    simp [hx]

namespace WorkshopVBc
variable (W : WorkshopVBc D s) (F : Raw.Factory D.arena) (J : ArchKitVBc D.arena) (l : LayoutVBc u M)
    (S : SwitchV D.arena M) (i : u.IndexBc) {X : D.script.R}

def turn : D.script.R ≃+* D.script.R :=
  let h := W.bend_unit l S i
  MulSemiringAction.toRingEquiv _ _ (ConjAct.toConjAct
    (⟨Ring.inverse (W.bend l S i), _, Ring.inverse_mul_cancel _ h,
      Ring.mul_inverse_cancel _ h⟩ : D.script.Rˣ))

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma turn_apply : W.turn l S i X = Ring.inverse (W.bend l S i) * X * W.bend l S i := rfl

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma turn_raw (P a) : W.turn l S i (W.raw F i P a) = W.term F l S i P a := rfl

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma turn_testF (t : u.ΓBc) :
    W.turn l S none (W.frameF J t).raw = W.testF J l (S.β none) t := by
  rw [turn_apply,bend_inv,testF,ArchKitVBc.torTest,Op.inflate_mul,Op.inflate_mul]; rfl

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma turn_testO (i : Fin u.capBc) (axis : Fin u.dim) :
    W.turn l S (some i) (W.frameO J i axis).raw = W.testO J l i (S.β (some i)) axis := by
  rw [turn_apply,bend_inv,testO,ArchKitVBc.formalTest,Op.inflate_mul,Op.inflate_mul,
    ← Op.inflate_subport,← Op.inflate_subport,both_fst]
  rfl

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma turn_overflow (h : OverflowVBc W X) : OverflowVBc W (W.turn l S i X) := by
  intro x y g he
  rw [turn_apply, bend_inv, bend, twistVBc, twistVBc, Op.IJ,Op.IJ,
    Op.Cb, Op.GS] at he
  exact h _ _ _ he

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma turn_shift (hp : X.Pure) (f : Gate)
    (h : ∀ x y g, X.coeff x y g ≠ 0 →
      (by refine Pin21.pred (adB1 (adB1 start (ifst (W.station i x))) (ifst (W.station i y))) ?_; exact (fun ρ => S.scalarGatesBc l i ρ.2 = S.scalarGatesBc l i ρ.1.2 * f))) :
    W.turn l S i X = X * Op.gate f := by
  have hs : X * W.bend l S i = W.bend l S i * Op.gate f * X := by
    rw [bend,twistVBc,Op.IJ, ← Op.LF,Op.TM]
    apply shift_control hp
    intro x y g he
    have k := h x y g he
    (revert k; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) (W.station i)) y) x) _).use ?_; rintro ⟨⟨⟨⟨⟨_,n⟩,U⟩,st⟩,y⟩,x⟩ k)
    exact k
  rw [turn_apply, mul_assoc,hs,mul_assoc,← mul_assoc,
    Ring.inverse_mul_cancel _ (W.bend_unit ..), one_mul, (hp.commute _).eq]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma turn_fixed (hp : X.Pure)
    (h : ∀ x y g, X.coeff x y g ≠ 0 →
      ifst (W.station i x) = ifst (W.station i y)) : W.turn l S i X = X := by
  rw [W.turn_shift l S i hp 1, Op.gate_one,mul_one]
  intro x y g he
  have k := h _ _ _ he
  generalize ifst (W.station i x) = a at k ⊢
  generalize ifst (W.station i y) = b at k ⊢
  subst b
  refine (askSt (adB1 start a) _).use ?_
  rintro ⟨_,z⟩
  exact (mul_one _).symm

end WorkshopVBc
end OAI.NumberTheory.RFS.Jets
end
end

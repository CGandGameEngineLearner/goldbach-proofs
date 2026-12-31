import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part096
-- SPDX-License-Identifier: Apache-2.0

-- Extras
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Extras.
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
    (W : WorkshopVBc D s) (l : LayoutVBc u M) (S : SwitchV D.arena M) (i : u.IndexBc)

section
variable {A : Obj.{0}} [HIdx A] {p : HP D.S A} {B : HMatrix A A D.K}

def short (ε : ℝ) {K : Type} [Field K] (B : HMatrix A A K) : Prop :=
  (by refine Pin21.pred (adB1 (adB1 (adB1 start A) (idxFin (I:=A))) B) ?_; exact (fun ρ => ((@Matrix.rank ρ.1.1.2 ρ.1.1.2 K ρ.1.2 _ ρ.2 : ℕ) : ℝ) ≤ ε * (@Fintype.card ρ.1.1.2 ρ.1.2 : ℝ)))

set_option maxRecDepth 17000 in
set_option maxHeartbeats 900000 in
lemma mount_rank {ε : ℝ} (h : short ε B) (hε : 0 ≤ ε) :
    (mount D.script p B).rank ≤ ε := by
  rw [I6,Op.rank_inflate]
  refine ((Op.rank_hasSt _).le (M3 ε)).mpr (.of_le ?_)
  have e : (Op.ofMatrix B : Op A D.K Gate).matrix = B := Op.matrix_ofMatrix B
  (revert h e; refine (askSt (adB1 (adB1 (adB1 start A) (idxFin (I:=A))) B) _).use ?_; rintro ⟨⟨⟨_,A⟩,fin⟩,B⟩ h e; let _ := fin)
  rw [e,Nat.card_eq_fintype_card]
  by_cases hz : Fintype.card A = 0
  · simp [hz,hε]
  · exact (div_le_iff₀ (by positivity)).mpr h

set_option maxRecDepth 17000 in
set_option maxHeartbeats 900000 in
lemma turn_low (h : short (tinyVBc u) B) (r : (mount D.script p B).Rat D.n) :
    Low D.n (tinyVBc u) (W.turn l S i (mount D.script p B)) :=
  ⟨_,_,_,(W.bend_inv_good l S i).rat,r,(W.bend_good l S i).rat,c9,
    mount_rank h (by have := u.P_posBc; unfold tinyVBc; positivity),rfl⟩

set_option maxRecDepth 17000 in
set_option maxHeartbeats 900000 in
lemma mount_plain {a : (fixed ℝ)} (h : D7 B a) (hu : Workshop.qcm B) (ha : Grow 2 a (D.n:(fixed ℝ))) :
    Plain D.n p (mount D.script p B) := by
  refine ⟨qXL (D:=D.script) (p:=p) (X:=B),c9 (D:=D.script) (p:=p) (X:=B),?_,?_⟩
  · rw [I6]
    exact D7.rat (K:=D.K) (S:=D.S) (A:=A) (M:=B) (n:=D.n) h ha p
  · suffices isU : IsUnit B from isU.map (mount D.script p)
    rw [isUnit_iff_exists]
    (revert hu; refine (askSt (adB1 (adB1 (adB1 (adB1 start A) B) (idxFin (I:=A))) (idxDec (I:=A))) _).use ?_; rintro ⟨⟨⟨⟨_,A⟩,B⟩,f⟩,d⟩ hu)
    let _ := f
    let _ := d
    exact isUnit_iff_exists.mp (hu f d)

end

set_option maxRecDepth 17000 in
set_option maxHeartbeats 900000 in
lemma both_on (B) : OnPort W.port (mount D.script (W.both i) B) := by
  obtain ⟨p,hp⟩ := W.both_inside i
  exact OnPort.larger (q':=p) (hp ▸ (qXL (D:=D.script) (p:=W.both i) (X:=B)))

set_option maxRecDepth 17000 in
set_option maxHeartbeats 900000 in
lemma both_ne {B} {x y g} (h : (mount D.script (W.both i) B).coeff x y g ≠ 0) :
    B (ipair (W.station i x) (W.probe x)) (ipair (W.station i y) (W.probe y)) ≠ 0 := by
  rw [IG h,both_apply,both_apply] at h
  exact h

abbrev LeafOp (D : ActDataVBc u) (s : ℝ) (i : u.IndexBc) :=
  HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K

def sided {i} (B : LeafOp D s i) : Prop :=
  (by refine Pin21.pred (adB1 (adB1 start D.n) B) ?_; exact (fun ρ => ∀ x y : RelayVBc u ρ.1.2 s i × Fin (kStdVBc u ρ.1.2 s), ρ.2 x y ≠ 0 → Raw.Edge (u:=u) (d:=u.lvlBc i) x y))

set_option maxRecDepth 17000 in
set_option maxHeartbeats 900000 in
lemma sided_turn {B : LeafOp D s i} (hb : sided B) :
    W.turn l S i (mount D.script (W.both i) B) = mount D.script (W.both i) B := by
  refine W.turn_fixed l S i c9 (fun x y _ h => ?_)
  have k := W.both_ne i h
  (revert hb k; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) B) D.S) (W.station i)) x) W.probe) y) _).use ?_; rintro ⟨⟨⟨⟨⟨⟨⟨_,n⟩,B⟩,U⟩,st⟩,x⟩,pr⟩,y⟩ hb k)
  exact (hb _ _ k).1

set_option maxRecDepth 17000 in
set_option maxHeartbeats 900000 in
lemma sided_tri {B : LeafOp D s i} (hb : sided B) :
    TriVBc W (mount D.script (W.both i) B) := by
  intro x y g h
  have k := W.both_ne i h
  (revert hb k; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) B) D.S) (W.station i)) x) W.probe) y) _).use ?_; rintro ⟨⟨⟨⟨⟨⟨⟨_,n⟩,B⟩,U⟩,st⟩,x⟩,pr⟩,y⟩ hb k)
  exact (hb _ _ k).2

end WorkshopVBc
end OAI.NumberTheory.RFS.Jets
end
end

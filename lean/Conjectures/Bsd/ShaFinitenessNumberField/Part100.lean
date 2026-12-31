import Conjectures.Bsd.ShaFinitenessNumberField.Part097
import Conjectures.Bsd.ShaFinitenessNumberField.Part075
-- SPDX-License-Identifier: Apache-2.0

-- Legs
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Legs.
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

namespace OAI.NumberTheory.RFS.Jets.WorkshopV
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical Filter

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena) (J : ArchKitV D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) {P : D.arena.Zone}

private def HTotal (B : LeafOp D s none) : Prop :=
  (by refine Pin21.pred (adB1 (adB1 start D.n) B) ?_; exact (fun ρ => ∀ x y : RelayV u ρ.1.2 s none × Fin (kStdV u ρ.1.2 s), ρ.2 x y ≠ 0 → y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val))

private def spill (B : LeafOp D s none) : Prop :=
  (by refine Pin21.pred (adB1 (adB1 start D.n) B) ?_; exact (fun ρ => ∀ x y : RelayV u ρ.1.2 s none × Fin (kStdV u ρ.1.2 s), ρ.2 x y ≠ 0 → jStdV u ρ.1.2 s none + x.2.val ≤ x.1.2.2.val + y.2.val))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5600000 in
lemma fl_apply (x : D.S) : W.fl x = isnd (isnd (W.station none x)) := by
  unfold fl
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start D.n) D.S) (W.station none)) x) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨⟨⟨⟨_,n⟩,U⟩,st⟩,x⟩); rfl

include W in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 1400000 in
private lemma fek_get (hp : (F.table none).Site P) (a : F.Path none) :
    ∃ c : ℝ, ∃ B : LeafOp D s none, D7 B ((↑(u.j D.n s none + u.k D.n s) : (fixed ℝ)) * std c) ∧
        sided B ∧ HTotal B ∧ spill (rawMat F none P a - B * rawMat F none P (F.quiet none)) := by
  obtain ⟨c,h⟩ := (F.table none).overlap rfl hp a
  refine ⟨c,?_⟩
  have hj := W.late none h
  revert hj
  refine (askSt (adB1 (adB1 start D.n) (idxFin (I:=WheelIdx D s none))) _).use ?_
  dsimp only [askSt,imB1]
  rintro ⟨⟨_,n⟩,fin⟩ hj
  have eqfin := Subsingleton.elim fin (inferInstance : Fintype (RelayV u n s none × Fin (kStdV u n s)))
  cases eqfin
  refine Exists.elim (hj (kStdV u n s)) ?_
  intro B hb
  refine ⟨B,?_,fun x y k => (hb.2.1 x y k).1,fun x y k => (hb.2.1 x y k).2,hb.2.2⟩
  have htag := hb.1
  rw [← Nat.cast_add] at htag
  exact Conjectures.Bsd.WorldIndex.tag (K:=D.K) htag

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1400000 in
private lemma total_mount {B : LeafOp D s none} (b₃ : HTotal B) :
    TotalV W (mount D.script (W.both none) B) := by
  intro x y g h
  have k := W.both_ne none h
  rw [fl_apply,fl_apply]
  (revert b₃ k; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) B) D.S) (W.station none)) x) W.probe) y) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨⟨⟨⟨⟨⟨⟨_,n⟩,B⟩,U⟩,st⟩,x⟩,pr⟩,y⟩ b₃ k)
  exact b₃ _ _ k

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1400000 in
private lemma spill_mount {C : LeafOp D s none} (b₄ : spill C) :
    OverflowV W (mount D.script (W.both none) C) := by
  intro x y g k
  have ne := W.both_ne none k
  rw [fl_apply]
  (revert b₄ ne; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) C) D.S) (W.station none)) x) W.probe) y) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨⟨⟨⟨⟨⟨⟨_,n⟩,C⟩,U⟩,st⟩,x⟩,pr⟩,y⟩ b₄ ne)
  exact b₄ _ _ ne


set_option maxRecDepth 24000 in
set_option maxHeartbeats 1400000 in
lemma step_fek (hp : (F.table none).Site P) (a : F.Path none) :
    StepV W J l S (W.term F l S none P (F.quiet none)) (W.term F l S none P a) := by
  obtain ⟨c,B,b₁,b₂,b₃,b₄⟩ := W.fek_get F hp a
  right
  refine ⟨mount D.script (W.both none) B, W.both_on .., c9 (D:=D.script) (p:=W.both none) (X:=B),
    D7.rat (K:=D.K) (S:=D.S) (A:=WheelIdx D s none) (M:=B) (n:=D.n) b₁ (W.coarse none c) (W.both none), W.sided_tri none b₂, W.total_mount b₃, ?_⟩
  rw [← turn_raw, ← turn_raw, ← W.sided_turn l S none b₂, ← map_mul, ← map_sub]
  apply turn_overflow
  rw [raw_mount, raw_mount, ← map_mul, ← map_sub]
  exact W.spill_mount b₄

variable (i : Fin u.cap)

private def OM (c : ℝ) (B : LeafOp D s (some i)) : Prop :=
  (by refine Pin21.pred (adB1 (adB1 start D.n) B) ?_; exact (fun ρ => Raw.Trim (u:=u) (d:=u.lvl (some i)) (((jStdV u ρ.1.2 s (some i) : ℝ) + kStdV u ρ.1.2 s) * c) ρ.2))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5600000 in
private lemma om_side {c B} (hb : OM (D := D) (s := s) i c B) :
    SideV W (mount D.script (W.both (some i)) B) ∧
      W.turn l S (some i) (mount D.script (W.both (some i)) B) =
        mount D.script (W.both (some i)) B := by
  have hs : sided B := by
    (revert hb; refine (askSt (adB1 (adB1 start D.n) B) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨⟨_,n⟩,B⟩ hb); exact hb.edge
  have hp : Plain D.n (W.both (some i)) (mount D.script (W.both (some i)) B) := by
    refine mount_plain (D:=D) (B:=B) (p:=W.both (some i)) ?_ ?_ (W.coarse (some i) c)
    · (revert hb; refine (askSt (adB1 (adB1 start D.n) B) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨⟨_,n⟩,B⟩ hb); have ht := hb.tag; rw [← Nat.cast_add] at ht; exact Conjectures.Bsd.WorldIndex.tag (K:=D.K) ht
    · (revert hb; refine (askSt (adB1 (adB1 start D.n) B) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨⟨_,n⟩,B⟩ hb); exact Workshop.qGj B hb.unit
  exact ⟨⟨⟨W.both_on ..,hp.pure,hp.rat,hp.unit⟩, W.sided_tri (some i) hs,
    fun _ _ _ h => Op.diag_inflate (W.orth_fl_both i) h⟩, W.sided_turn l S (some i) hs⟩

private def OMat (e : Fin u.dim) : LeafOp D s (some i) :=
  (by refine (imB1 (adB1 start D.n) _).pick ?_; exact (fun ρ => J.formal (u.lvl (some i)) (jStdV u ρ.2 s (some i)) (kStdV u ρ.2 s) e))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5600000 in
lemma step_ord (hp : (F.table (some i)).Site P)
    {a b : F.Path (some i)} {e : Fin u.dim} {c : ℝ}
    (h : ∀ᶠ j in atTop, (F.table (some i)).Link J P a b e c j) :
    StepV W J l S (W.term F l S (some i) P a) (W.term F l S (some i) P b) := by
  obtain ⟨L,R,hL,hR,h⟩ :
      ∃ L R : LeafOp D s (some i), OM i c L ∧ OM i c R ∧
        short (tinyV u) (rawMat F (some i) P b -
          L * OMat J i e * R * rawMat F (some i) P a) := by
    have hj := W.late (some i) h
    revert hj
    refine (askSt (adB1 (adB1 start D.n) (idxFin (I:=WheelIdx D s (some i)))) _).use ?_
    dsimp only [askSt,imB1]
    rintro ⟨⟨_,n⟩,fin⟩ hj
    have eqfin := Subsingleton.elim fin (inferInstance : Fintype (RelayV u n s (some i) × Fin (kStdV u n s)))
    cases eqfin
    exact hj (kStdV u n s)
  obtain ⟨sl,tl⟩ := om_side W l S i hL
  obtain ⟨sr,tr⟩ := om_side W l S i hR
  left
  refine ⟨i,e,_,_,sl,sr,?_⟩
  rw [← tl, ← tr, ← W.turn_testO _ l S i e, ← turn_raw, ← turn_raw, ← map_mul,
    ← map_mul, ← map_mul, ← map_sub]
  have rf := (W.frameO_valid J i e).good.rat
  have r := (W.raw_rat F (some i) hp b).sub
    (((sl.rat.mul rf).mul sr.rat).mul (W.raw_rat F (some i) hp a))
  rw [show (W.frameO J i e).raw =
    mount D.script (W.both (some i)) (OMat J i e) by
      rw [I6]; change Op.inflate _ (ArchKitV.formalOp ..) = _
      refine congrArg (Op.inflate _) ?_
      (refine (askSt (adB1 start D.n) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨_,n⟩); rfl,
    raw_mount,raw_mount,← map_mul,← map_mul,← map_mul,← map_sub] at r ⊢
  exact W.turn_low l S (some i) h r

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5600000 in
lemma leg (i) (hp : (F.table i).Site P) (a : F.Path i) :
    ∃ b : ℕ → F.Path i, b 0 = F.quiet i ∧ b (2*u.dim) = a ∧
      ∀ n < 2*u.dim, StepV W F.arch l S
        (W.term F l S i P (b n)) (W.term F l S i P (b (n+1))) := by
  cases i with
  | none =>
    refine ⟨fun n => if n = 0 then F.quiet none else a, ite_eq_left rfl,
      ite_eq_right (by have := u.dim_pos; omega), ?_⟩
    rintro (_|n) _
    · exact W.step_fek F _ l S hp a
    · exact .refl
  | some i =>
    obtain ⟨b,h₀,hf,h⟩ := (F.table (some i)).walk rfl (F.calibrated _) hp a
    refine ⟨b,h₀,hf,fun n hn => ?_⟩
    rcases h n hn with e|⟨_,_,h⟩
    · rw [e]; exact .refl
    · exact W.step_ord F _ l S i hp h

end OAI.NumberTheory.RFS.Jets.WorkshopV
end
end

-- JetsWalk
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Walk.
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

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    {W : WorkshopV D s} {F : Raw.Factory D.arena} {J : ArchKitV D.arena}
    {l : LayoutV u M} {S : SwitchV D.arena M}

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma OverflowV.mul_right {X Y : D.script.R} (h : OverflowV W X) (g : TriV W Y) :
    OverflowV W (X * Y) := by
  intro x y a ha
  obtain ⟨_,_,_,h₁,h₂⟩ := via ha
  exact (h _ _ _ h₁).trans (by gcongr; exact g _ _ _ h₂)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma StepV.mul_right {X Y Z : D.script.R} (h : StepV W J l S X Y)
    (r : Z.Rat D.n) (t : TriV W Z) :
    StepV W J l S (X*Z) (Y*Z) := by
  rcases h with ⟨i,e,P,Q,p,q,h⟩|⟨Q,o,p,q,a,b,h⟩
  · exact .inl ⟨i,e,P,Q,p,q,by rw [← mul_assoc, ← sub_mul]; exact h.mul_right r⟩
  · exact .inr ⟨Q,o,p,q,a,b,by rw [← mul_assoc, ← sub_mul]; exact h.mul_right t⟩

section
variable {α : Type} {r : α → α → Prop}

private def Via (r : α → α → Prop) (n : ℕ) (x y : α) : Prop :=
  ∃ f : ℕ → α, f 0 = x ∧ f n = y ∧ ∀ i < n, r (f i) (f (i+1))

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
private lemma Via.append {n m : ℕ} {x y z : α} (h : Via r n x y) (g : Via r m y z) :
    Via r (n+m) x z := by
  obtain ⟨a,ha,ea,h⟩ := h
  obtain ⟨b,hb,eb,g⟩ := g
  let f i := if i < n then a i else b (i-n)
  have left i (hi : i ≤ n) : f i = a i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [f,hb,ea]
    exact ite_eq_left lt
  have right i (hi : n ≤ i) : f i = b (i-n) := ite_eq_right (not_lt.mpr hi)
  refine ⟨f,(left 0 (by omega)).trans ha,by simp [f,eb],fun i hi => ?_⟩
  rcases lt_or_ge i n with hlt|hle
  · rw [left i hlt.le,left _ hlt]
    exact h i hlt
  · rw [right i hle,right _ (by omega),show i+1-n = (i-n)+1 by omega]
    exact g _ (by omega)

end

namespace WorkshopV
variable (W F l S)
    (σ : D.script.Br) (P : u.Index → D.arena.Zone)
    (hp : ∀ i, (F.table i).Site (P i))

include hp

open Function

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
private lemma change_one {A B : List u.Index} {i} (he : wheelV u = A ++ i :: B)
    {b : F.Paths} (hq : ∀ j ∉ i :: B, b j = F.quiet j) {x y}
    (h : StepV W F.arch l S (W.term F l S i (P i) x) (W.term F l S i (P i) y)) :
    StepV W F.arch l S (W.ride F l S σ P (update b i x)) (W.ride F l S σ P (update b i y)) := by
  let f j z := W.term F l S j (P j) z
  let Z := run (A ++ B) (fun j => f j (b j)) * Op.gate ((permV D l σ)⁻¹)
  have e z : W.ride F l S σ P (update b i z) = f i z * Z := by
    obtain ⟨_,nd,disj⟩ := List.nodup_append.mp (he ▸ wheel_ndV u)
    have left j (hj : j ∈ A) : j ∉ i :: B := fun h => disj j hj j h rfl
    have ne j (hj : j ∈ A) : j ≠ i := fun h => left j hj (List.mem_cons.mpr (.inl h))
    have c : Commute (run A (fun j => f j (b j))) (f i z) := by
      refine (zsF (fun j hj => ?_)).symm
      rw [hq j (left j hj)]
      exact (W.center_term F l S (ne j hj) (hp j) _ _).symm
    have run_eq (L) (h : ∀ j ∈ L, j ≠ i) :
        run L (fun j => f j (update b i z j)) = run L (fun j => f j (b j)) :=
      run_congr fun j hj => congrArg _ (update_of_ne (h j hj) ..)
    unfold Z
    change run (wheelV u) (fun j => f j (update b i z j)) * _ = _
    rw [he,zsB,pD,run_eq _ ne,run_eq B,update_self,
      zsB,c.left_comm,mul_assoc]
    exact fun j hj he => (List.nodup_cons.mp nd).1 (he ▸ hj)
  rw [e,e]
  refine h.mul_right ?_ ?_
  · exact (s9 Op.rat_one Op.Rat.mul
      (fun j => W.term_rat F l S j (hp j) _)).mul (Op.rat_gate _)
  · exact (s9 TriV.one TriV.mul
      (fun j => W.term_tri F l S j _ (hp j))).mul (TriV.gate _)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
private lemma sequence {A B : List u.Index} (he : wheelV u = A ++ B)
    {b : F.Paths} (hq : ∀ j ∉ B, b j = F.quiet j) :
    Via (fun x y => StepV W F.arch l S (W.ride F l S σ P x) (W.ride F l S σ P y))
      (2*u.dim*B.length) F.quiet b := by
  induction B generalizing A b with
  | nil =>
    rw [List.length_nil,mul_zero]
    exact ⟨fun _ => b,funext fun j => hq j (by simp),rfl,by simp⟩
  | cons i B ih =>
    rw [List.length_cons,mul_add,mul_one]
    apply Via.append (y := update b i (F.quiet i))
    · refine ih (A := A ++ [i]) (by simpa using he) (fun j hj => ?_)
      by_cases h : j = i
      · subst j
        exact update_self ..
      rw [update_of_ne h]
      exact hq j (by simp [h,hj])
    · obtain ⟨a,h₀,hf,h⟩ := W.leg F l S i (hp i) (b i)
      exact ⟨fun n => update b i (a n),congrArg _ h₀,by simp [hf],
        fun n hn => W.change_one F l S σ P hp he hq (h n hn)⟩

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3700000 in
lemma close (b : F.Paths) :
    CloseV W F.arch l S (W.ride F l S σ P F.quiet) (W.ride F l S σ P b) := by
  have h := W.sequence F l S σ P hp (A := []) (B := wheelV u) rfl (b := b) (by
    intro j hj
    exfalso
    exact hj (by cases j <;> simp [wheelV]))
  rw [wheel_lengthV] at h
  obtain ⟨f,h₀,hf,h⟩ := h
  refine ⟨W.eligible F l S hp σ b,fun n => W.ride F l S σ P (f n),
    congrArg _ h₀,congrArg _ hf,fun n => ⟨W.eligible F l S hp σ _,?_⟩,h⟩
  exact (s9 TriV.one TriV.mul (fun j => W.term_tri F l S j _ (hp j))).mul (TriV.gate _)

end WorkshopV
end OAI.NumberTheory.RFS.Jets
end
end

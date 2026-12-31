import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part098
-- SPDX-License-Identifier: Apache-2.0

-- Protect
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Protect.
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

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

variable {u : ParamV} {M : Type} {D : ActDataVBc u} {s : ℝ}
    (W : WorkshopVBc D s) (F : Raw.Factory D.arena)
    (l : LayoutVBc u M) (S : SwitchV D.arena M) (i : Fin u.capBc) (t : u.ΓBc)

def bare : D.script.R :=
  W.raw F (some i) (F.torBc (some i) t) (F.quietBc (some i))

private abbrev OOp (D : ActDataVBc u) (s : ℝ) (i : Fin u.capBc) :=
  HMatrix (StationVBc u D.n s (some i)) (StationVBc u D.n s (some i)) D.K

private def ClearAt (n : ℕ) (E : Matrix (RelayVBc u n s (some i)) (RelayVBc u n s (some i)) D.K) : Prop :=
  let M : Matrix (RelayVBc u n s (some i)) (RelayVBc u n s (some i)) D.K :=
    (F.table (some i)).stem (F.torBc (some i) t) (jStdVBc u n s (some i))
  E.IsDiag ∧ ∀ x y, (M * E) x y ≠ 0 → y.1.val = x.1.val + (D.arena.iso t).val

private def Cleared (E : OOp D s i) : Prop :=
  (by refine Pin21.pred (adB1 (adB1 start D.n) E) ?_; exact (fun ρ => ClearAt (s:=s) F i t ρ.1.2 ρ.2))

variable {ε : ℝ}

private lemma diag_rank_estimate {A : Type} [Fintype A] [DecidableEq A]
    {K : Type} [Field K] (bad : Finset A)
    (hb : (bad.card : ℝ) ≤ ε * Fintype.card A) :
    ((1 - Matrix.diagonal (fun x => if x ∈ bad then (0 : K) else 1)).rank : ℝ) ≤
      ε * Fintype.card A := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.rank_diagonal]
  refine le_trans (le_of_eq (congrArg Nat.cast ?_)) hb
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
    by_cases hx : x ∈ bad <;> simp [hx])

set_option maxRecDepth 14000 in
set_option maxHeartbeats 210000 in
private lemma clear_any {A : Type} [f : Fintype A] [d : DecidableEq A]
    {K : Conjectures.Bsd.ShaAvCoarseV1.Amb} (M : Matrix A A K)
    (R : A → A → Prop) (bad : Finset A) (hb : (bad.card : ℝ) ≤ ε * Fintype.card A)
    (h : ∀ x y, y ∉ bad → M x y ≠ 0 → R x y) :
    ∀ (fin : Fintype A) (dec : DecidableEq A), ∃ E : Matrix A A K, Tag E 0 ∧
      (letI := fin; letI := dec; ((1 - E).rank : ℝ) ≤ ε * Fintype.card A) ∧
      (letI := f; E.IsDiag ∧ ∀ x y, (M * E) x y ≠ 0 → R x y) := by
  intro fin dec
  cases Subsingleton.elim f fin
  cases Subsingleton.elim d dec
  let E := Matrix.diagonal (fun x => if x ∈ bad then (0 : K) else 1)
  have rankE := diag_rank_estimate (K:=K) bad hb
  have tagE : Tag E 0 := by
    refine ⟨_,WFinite.zero,fun w => le_rfl,(map_zero asum).le,fun w x y => ?_⟩
    unfold E
    rw [Matrix.diagonal_apply]
    split_ifs <;> simp
  have ca : E.IsDiag ∧ ∀ x y, (M * E) x y ≠ 0 → R x y := by
    refine ⟨Matrix.isDiag_diagonal _,?_⟩
    intro x y ne
    unfold E at ne
    rw [Matrix.mul_diagonal] at ne
    split at ne
    · exact (ne (mul_zero _)).elim
    exact h x y ‹_› (left_ne_zero_of_mul ne)
  refine ⟨E, tagE, ?_, ca⟩
  exact rankE

include W in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 1800000 in
private lemma cleared_exists (hε : 0 < ε) :
    ∃ E : OOp D s i, D7 E 0 ∧ short ε (1 - E) ∧ Cleared F i t E := by
  let fw : ∀ n, Fintype (RelayVBc u n s (some i)) := fun _ => inferInstance
  let dw : ∀ n, DecidableEq (RelayVBc u n s (some i)) := fun _ => inferInstance
  have hj := W.late (some i) ((F.table (some i)).endpointBc rfl hε)
  revert hj
  refine (askSt (adB1 (adB1 (adB1 start D.n) (idxFin (I:=StationVBc u D.n s (some i)))) (idxDec (I:=StationVBc u D.n s (some i)))) _).use ?_
  intro ρ hj
  refine Exists.elim hj ?_
  intro bad hb
  let n : ℕ := ρ.1.1.2
  have ex := clear_any (K:=D.K) (f:=fw n) (d:=dw n) (A:=RelayVBc u n s (some i))
    ((F.table (some i)).stem (F.torBc (some i) t) (jStdVBc u n s (some i)))
    (fun x y => y.1.val = x.1.val + (D.arena.iso t).val)
    bad hb.1 (hb.2 t) ρ.1.2 ρ.2
  refine Exists.elim ex ?_
  intro B hx
  refine ⟨B,?_,?_,?_⟩
  · exact hx.1
  · exact hx.2.1
  · unfold ClearAt
    exact hx.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1800000 in
lemma bare_plain : Plain D.n (W.station (some i)) (W.bare F i t) :=
  let h := F.site_tBc (some i) t
  ⟨W.raw_station F _ h, W.raw_pure .., W.raw_rat F _ h _, W.raw_unit F _ _ h⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1800000 in
lemma drag_rat (j : u.IndexBc) : (W.drag F l S j t).Rat D.n :=
  (W.term_rat F l S j (F.site_tBc j t) _).mul (Op.rat_gate _)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1800000 in
lemma drag_on : OnPort (W.station (some i)) (W.drag F l S (some i) t) := by
  rw [drag,term,bend_inv]
  exact ((OnPort.mul ⟨_,rfl⟩ (W.bare_plain F i t).onPort).mul
    (W.bend_station ..)).mul (OnPort.gate _)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1800000 in
lemma drag_protected (hε : 0 < ε) :
    ∃ P : D.script.R, OnPort (W.station (some i)) P ∧ P.Pure ∧ P.Rat D.n ∧
      (1 - P).rank ≤ ε ∧
      W.drag F l S (some i) t * P = W.bare F i t * P := by
  obtain ⟨E,ht,hs,he⟩ := cleared_exists W F i t hε
  let P := mount D.script (W.station (some i)) E
  have pure : P.Pure := c9 (D:=D.script) (p:=W.station (some i)) (X:=E)
  refine ⟨P,qXL (D:=D.script) (p:=W.station (some i)) (X:=E),pure,D7.rat (K:=D.K) (S:=D.S) (A:=StationVBc u D.n s (some i)) (M:=E) (n:=D.n) ht (Grow.zero _) (W.station (some i)),?_,?_⟩
  · convert mount_rank (p := W.station (some i)) hs hε.le using 2
    rw [map_sub,map_one]
  have fix : W.turn l S (some i) P = P := by
    refine W.turn_fixed l S (some i) pure (fun x y _ ne => ?_)
    unfold P at ne
    rw [IG ne] at ne
    (revert he ne; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) E) D.S) (W.station (some i))) x) y) _).use ?_; dsimp only [askSt,imB1]; rintro ⟨⟨⟨⟨⟨⟨_,n⟩,E⟩,U⟩,st⟩,x⟩,y⟩ he ne)
    exact congrArg Prod.fst (by_contra fun h => ne (he.1 h))
  let f := fun m => S.β (some i) m • t
  have twist :
      W.turn l S (some i) (W.bare F i t * P) = W.bare F i t * P * Op.gate (l.shift f) := by
    apply W.turn_shift l S (some i) ((W.bare_plain F i t).pure.mul pure)
    intro x y g ne
    unfold P bare at ne
    rw [W.raw_center F _ (F.site_tBc _ t), ← map_mul] at ne
    rw [IG ne] at ne
    revert he ne
    refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) E) D.S) (W.station (some i))) x) y) (idxFin (I:=StationVBc u D.n s (some i)))) _).use ?_
    dsimp only [askSt,imB1]
    rintro ⟨⟨⟨⟨⟨⟨⟨_,n⟩,E⟩,U⟩,st⟩,x⟩,y⟩,fin⟩ he ne
    have eqfin := Subsingleton.elim fin (inferInstance : Fintype (RelayVBc u n s (some i)))
    cases eqfin
    let k := GridV.inc (dim := u.dim) (u.lvl_dvdBc (some i))
    have e := he.2 _ _ ne
    replace e : k _ = k _ + D.arena.iso t := Subtype.ext e
    rw [Conjectures.Bsd.ShaAvArenaV2.SwitchV.scalarGatesBc,gatesVBc,gatesVBc,e, ← l.shift_add]
    refine congrArg _ (funext fun m => ?_)
    rw [map_add,AddEquiv.symm_apply_apply,smul_add]; rfl
  rw [map_mul,bare,turn_raw,fix] at twist
  rw [drag,(pure.commute _).symm.right_comm,twist,mul_assoc, ← Op.gate_mul,
    ← l.shift_add, show (fun m => -_) = -f from rfl,add_neg_cancel,l.shift_zero,Op.gate_one,mul_one]
  rfl

end OAI.NumberTheory.RFS.Jets.WorkshopVBc
end
end

-- RankAux
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Finish and ShaFiniteness.Jets.Rank.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS.Jets.WorkshopVBc

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

open Matrix in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 850000 in
private lemma mtx_card_rank {ι K : Type*} [Fintype ι] [Field K]
    (A : Matrix ι ι K) : (A.rank : Cardinal) = (Matrix.toLin' A).rank :=
  Module.finrank_eq_rank _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 850000 in
private lemma rank_addNF {ι K : Type*} [Fintype ι] [Field K] (A B : Matrix ι ι K) :
    (A+B).rank ≤ A.rank + B.rank := by
  simpa only [← map_add, ← mtx_card_rank, ← Nat.cast_add, Nat.cast_le] using
    LinearMap.rank_add_le (Matrix.toLin' A) (Matrix.toLin' B)

private lemma one_entry_rank {ι K : Type} [Fintype ι] [Field K]
    (X Y : Matrix ι ι (MonoidAlgebra K Gate)) :
    ((X + Y).map (fun a => a.coeff 1)).rank ≤
      (X.map (fun a => a.coeff 1)).rank + (Y.map (fun a => a.coeff 1)).rank := by
  have h : (X + Y).map (fun a => a.coeff 1) =
      X.map (fun a => a.coeff 1) + Y.map (fun a => a.coeff 1) := by ext; simp
  rw [h]
  exact rank_addNF _ _

private lemma one_entry_bound {ι K : Type} [Fintype ι] [Field K]
    (X Y : Matrix ι ι (MonoidAlgebra K Gate)) :
    (((X + Y).map (fun a => a.coeff 1)).rank : ℝ) / Nat.card ι ≤
      ((X.map (fun a => a.coeff 1)).rank : ℝ) / Nat.card ι +
      ((Y.map (fun a => a.coeff 1)).rank : ℝ) / Nat.card ι := by
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le]
  exact one_entry_rank X Y

variable {A : Obj.{0}} [HIdx A] {K : Type} [Field K]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 850000 in
lemma rank_add_le (X Y : Op A K Gate) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  refine ((Op.rank_hasSt (X + Y)).le (X.rank_hasSt.add Y.rank_hasSt)).mpr (.of_le ?_)
  (refine (ask (ad (ad (ad (ad start A) (idxFin (I:=A))) X) Y) _).use ?_; rintro ⟨⟨⟨⟨_,A⟩,f⟩,X⟩,Y⟩; let _ := f)
  exact one_entry_bound (ι:=A) (K:=K) X Y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 850000 in
lemma rank_empty : (0 : Op A K Gate).rank ≤ 0 := by
  refine ((Op.rank_hasSt _).le HasSt.zero).mpr (.of_le ?_)
  (refine (ask (ad (ad start A) (idxFin (I:=A))) _).use ?_; rintro ⟨⟨_,A⟩,f⟩; let _ := f)
  simp
  rw [Matrix.map_zero _ (by rfl)]
  simp

end OAI.NumberTheory.RFS.Jets.WorkshopVBc
end
end

-- Finish
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Finish.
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

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

section

variable {A : Obj.{0}} [HIdx A] {K : Type} [Field K]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma rank_gap_mul {X Y : Op A K Gate} (hx : X.Pure) (hy : Y.Pure) :
    (1 - X * Y).rank ≤ (1 - X).rank + (1 - Y).rank := by
  rw [show 1 - X * Y = (1 - X) + X * (1 - Y) by simp [mul_sub]]
  exact (rank_add_le _ _).trans (add_le_add le_rfl (hx.rank_mul_le_right (Op.pure_one.sub hy)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma rank_gap {ι : Type} (L : List ι) {f : ι → Op A K Gate} (hp : ∀ i, (f i).Pure)
    {ε : ℝ} (h : ∀ i, (1 - f i).rank ≤ ε) :
    (1 - run L f).rank ≤ L.length * ε := by
  induction L with
  | nil => simpa using (rank_empty (A := A) (K := K))
  | cons i L ih =>
    rw [pD,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm,add_mul,one_mul]
    exact (rank_gap_mul (hp i) (s9 Op.pure_one Op.Pure.mul hp)).trans
      (add_le_add (h i) ih)

end

variable {u : ParamV} {M : Type} {D : ActDataVBc u} {s : ℝ}
    (W : WorkshopVBc D s) (F : Raw.Factory D.arena)
    (l : LayoutVBc u M) (S : SwitchV D.arena M)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma ordinary (t : Fin u.capBc → u.ΓBc) (δ : ℝ) (hε : 0 < δ) (hδ : u.capBc * δ = tinyVBc u) :
    ∃ R, Plain D.n W.pool R ∧ Low D.n (tinyVBc u)
      (run (List.finRange u.capBc) (fun i => W.drag F l S (some i) (t i)) - R) := by
  let L := List.finRange u.capBc
  let x i := W.drag F l S (some i) (t i)
  let y i := W.bare F i (t i)
  have hL : L.Nodup := List.nodup_finRange _
  have hy i := W.bare_plain F i (t i)
  have py : Plain D.n W.pool (run L y) :=
    s9 Plain.one Plain.mul
      (fun i => ⟨(hy i).onPort.larger,(hy i).pure,(hy i).rat,(hy i).unit⟩)
  have ex (i : Fin u.capBc) := @drag_protected u M D s W F l S i (t i) δ hε
  let p (i : Fin u.capBc) : D.script.R := (ex i).choose
  have ps (i : Fin u.capBc) := (ex i).choose_spec
  have hon i : OnPort (W.station (some i)) (p i) := (ps i).1
  have hp i : (p i).Pure := (ps i).2.1
  have hr i : (p i).Rat D.n := (ps i).2.2.1
  have hk i : (1 - p i).rank ≤ δ := (ps i).2.2.2.1
  have eq i : x i * p i = y i * p i := (ps i).2.2.2.2
  have e : run L x * run L p = run L y * run L p := by
    rw [← Zm hL, ← Zm hL]
    · exact run_congr (fun i _ => eq i)
    · exact fun i j h => (hon i).commute (hp i) (hy j).onPort
        (W.orth_station (by simpa using h))
    · exact fun i j h => (hon i).commute (hp i) (W.drag_on ..)
        (W.orth_station (by simpa using h))
  have hx : (run L x).Rat D.n :=
    s9 Op.rat_one Op.Rat.mul (fun _ => W.drag_rat ..)
  refine ⟨_,py,_,1 - run L p,1,hx.sub py.rat,
    Op.rat_one.sub (s9 Op.rat_one Op.Rat.mul hr),Op.rat_one,
    Op.pure_one.sub (s9 Op.pure_one Op.Pure.mul hp),?_,?_⟩
  · refine (rank_gap L hp hk).trans ?_
    unfold L
    rw [List.length_finRange, hδ]
  · rw [mul_one,mul_sub,mul_one,sub_mul,e,sub_self,sub_zero]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma endpoint (σ : D.script.Br) (t : u.IndexBc → u.ΓBc) :
    EndpointVBc W F.arch l S σ t
      (W.ride F l S σ (fun i => F.torBc i (t i)) F.quietBc) := by
  have hp i := F.site_tBc i (t i)
  refine ⟨W.eligible F l S hp _ _,W.onPool F l S hp _,?_⟩
  obtain ⟨δ,hε,hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (u.capBc : ℝ) * δ = tinyVBc u := by
    rw [u.cap_realBc]
    have := u.P_posBc
    refine ⟨tinyVBc u / (u.P ^ Conjectures.Bsd.ShaAvCoarseV1.SAV.Param.A),?_,mul_div_cancel₀ _ (pow_ne_zero _ u.P_posBc.ne')⟩
    unfold tinyVBc
    positivity
  obtain ⟨R,r,h⟩ := ordinary W F l S (fun i => t (some i)) δ hε hδ
  obtain ⟨P,Q,p,q,e⟩ := W.drag_distinguished F l S (t none)
  refine ⟨P,Q*R,p,q.mul r,?_⟩
  rw [final_drag,wheelVBc,pD, ← mul_assoc _ Q, ← e, ← mul_sub,run,List.map_map]
  exact h.mul_left (W.drag_rat ..)

end OAI.NumberTheory.RFS.Jets.WorkshopVBc
end
end

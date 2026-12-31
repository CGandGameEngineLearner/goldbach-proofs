import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part100
-- SPDX-License-Identifier: Apache-2.0

-- RamBridge
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.RamBridge.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open Conjectures.Bsd.ShaAvArenaV2.Jets (CoordV)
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

private def gaugeMat (σ : D.script.Br) (r : ℕ) :
    HMatrix (ProbeVBc u D.n s) (ProbeVBc u D.n s) D.K :=
  (by refine (imB1 (adB1 start D.n) _).pick ?_; exact (fun ρ => Gauge.rows (D.arena.h σ) (kStdVBc u ρ.2 s) r))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3700000 in
private lemma gauge_mount (σ : D.script.Br) (r : ℕ) :
    W.gauge.G r σ = mount D.script W.probe (gaugeMat σ r) := by
  rw [I6]
  change Op.inflate W.probe (Gauge.Gmat _ (std (D.arena.h σ)) (std r)) = _
  rw [Gauge.Gmat]
  congr 2
  (refine (askSt (adB1 start D.n) _).use ?_; rintro ⟨_,n⟩); rfl

private def bands (σ : D.script.Br) :
    Arr (fixed (Gauge.Band D.script)) (HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K) :=
  (by refine (imB1 (adB1 start D.n) _).pick ?_; exact (fun ρ => fun r : Gauge.Band D.script => separate (fun _ : CoordV u (u.lvlBc i) (jStdVBc u ρ.2 s i) => Gauge.rows (D.arena.h σ) (kStdVBc u ρ.2 s) r.val)))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3700000 in
private lemma gauge_bands (σ : D.script.Br) (r : Gauge.Band D.script) :
    W.gauge.G r.val σ = mount D.script (W.both i) (bands i σ (std r)) := by
  rw [gauge_mount, W.probe_both i]
  congr 1
  (refine (askSt (adB1 start D.n) _).use ?_; rintro ⟨_,n⟩)
  exact zAx _

variable {q : Nat.Primes} (w : FinEmb D.K q) (τ : D.script.Br)

open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NSA.Tiny Filter
private abbrev LeafNF (u : ParamV) (d j k : ℕ) := CoordV u d j × Fin k
/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P121 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3700000 in
lemma bandSum{a:Circle w τ->F.PathBc i}(r:Gauge.Band D.script)
  (C:Arr (fixed (Gauge.Band D.script)) (HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K))
  (hc:(by refine Pin21.pred (adB1 (adB1 start D.n) C) ?_;exact(λρ=>∀σ:Circle w τ,
      let U:=LeafNF u (u.lvlBc i) (jStdVBc u ρ.1.2 s i) (kStdVBc u ρ.1.2 s);let cc:Gauge.Band D.script->Matrix U U D.K:=ρ.2
      let G:=λt=>separate (λ _:CoordV u (u.lvlBc i) (jStdVBc u ρ.1.2 s i)=>
       Gauge.rows (D.arena.h σ.val) (kStdVBc u ρ.1.2 s) t)
      (∀t,LocalMat (w.comp σ.val) (ρ.2 t)) ∧
      (∑ t,cc t*G t.val)*(F.table i).forward (S.z i σ.val) (a σ) (jStdVBc u ρ.1.2 s i) (kStdVBc u ρ.1.2 s)=G r.val))) (σ:Circle w τ):
  (∑ t:Gauge.Band D.script,C (std t)*bands i σ.val (std t)) *
     rawMat F i (S.z i σ.val) (a σ)=bands i σ.val (std r):=by
 obtain⟨j,y,b⟩:=(adB1 (adB1 (adB1 start D.n) C) (idxFin (I:=WheelIdx D s i))).ok;let n:=λk=>(y k).1.1.2;let J:=λk=>jStdVBc u (n k) s i;let H:=λk=>kStdVBc u (n k) s;let L:=λk=>LeafNF u (u.lvlBc i) (J k) (H k)
 let G:=λk (t:Gauge.Band D.script)=>
  separate (λ _:CoordV u (u.lvlBc i) (J k)=>Gauge.rows (D.arena.h σ.val) (H k) t.val)
 have l:Rep j D.n n:=b.1.1.2;have d:Rep j (u.jBc D.n s i) J:=by exact zr (zm zk l)
 have g:Rep j (u.kBc D.n s) H:=by exact zr (zm zk l)
 have p:Rep j (WheelIdx D s i) L:=
  rep_prod (rep_prod (rep_std _ (GridV u.dim (u.lvlBc i))) (rep_prod (rep_hfin (NSA.Lift.rep_map (fun m => m^(u.dim+1)) d)) (rep_hfin d))) (rep_hfin g)
 have q:Rep j (bands (s:=s) i σ.val) G:=by exact zr (zm zk l)
 have f:Rep j (rawMat (s:=s) F i (S.z i σ.val) (a σ))
    (λk=>(F.table i).forward (S.z i σ.val) (a σ) (J k) (H k)):=by exact zr (zm zk l)
 have e:=P8 (rep_std j (Gauge.Band D.script)) (repMatrix D.K p p) q (rep_std j r);have m:=(tr_readProp _ _ _ _ (zm (zm zk l) b.1.2)).mp hc;let X:=λk=>(F.table i).forward (S.z i σ.val) (a σ) (J k) (H k);let Q:∀k,Gauge.Band D.script->Matrix (L k) (L k) D.K:=λk=>(y k).1.2;have v:=m.mono (λk h=>Workshop.qh8 (U:=L k) (K:=D.K) (Q k) (G k) (X k) (G k r) (h σ).2 (y k).2)
 exact Workshop.qiV (K:=D.K) (ι:=Gauge.Band D.script) (A:=WheelIdx D s i) (r:=j)
  (C:=C) (B:=bands i σ.val) (X:=rawMat F i (S.z i σ.val) (a σ)) (Y:=bands i σ.val (std r))
  (U:=L) (ft:=λk=>(y k).2) (c:=Q) (b:=G) (x:=X) (y:=λk=>G k r)
  p b.2 b.1.2 q f e v

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3700000 in
lemma raw_rows (hot : D.arena.Hot q) :
    ∃ a : Circle w τ → F.PathBc i,
      (¬ S.Involved w → ∀ σ, a σ = F.quietBc i) ∧
      (∀ σ, (F.table i).LocalPathBc (w.comp σ.val) (S.z i σ.val) (a σ)) ∧
      W.gauge.RowCert w τ (fun σ => W.raw F i (S.z i σ.val) (a σ)) := by
  obtain ⟨a,ha,hlocal,h⟩ := (F.table i).ram_pathBc S i rfl hot w τ
  refine ⟨a, fun hn => ha (fun σ => ?_), hlocal, fun r => ?_⟩
  · by_contra hne; exact hn ⟨i,σ.val,τ,σ.property,hne⟩
  obtain ⟨C,hC⟩ : ∃ C : Arr (fixed (Gauge.Band D.script)) (HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K),
      (by refine Pin21.pred (adB1 (adB1 start D.n) C) ?_;exact(λρ=>∀σ:Circle w τ,
      let U:=LeafNF u (u.lvlBc i) (jStdVBc u ρ.1.2 s i) (kStdVBc u ρ.1.2 s);let cc:Gauge.Band D.script->Matrix U U D.K:=ρ.2
      let G:=λt=>separate (λ _:CoordV u (u.lvlBc i) (jStdVBc u ρ.1.2 s i)=>
       Gauge.rows (D.arena.h σ.val) (kStdVBc u ρ.1.2 s) t)
      (∀t,LocalMat (w.comp σ.val) (ρ.2 t)) ∧
      (∑ t,cc t*G t.val)*(F.table i).forward (S.z i σ.val) (a σ) (jStdVBc u ρ.1.2 s i) (kStdVBc u ρ.1.2 s)=G r.val)) := by
    have hj := W.late i h
    (revert hj; refine (askSt (adB1 start D.n) _).use ?_; rintro ⟨_,n⟩ hj)
    exact hj _ r.val
  refine ⟨fun t => mount D.script (W.both i) (C (std t)), fun σ => ⟨fun t => ?_, ?_⟩⟩
  · apply Yh
    (revert hC; refine (askSt (adB1 (adB1 start D.n) C) _).use ?_; rintro ⟨⟨_,n⟩,C⟩ hC)
    exact (hC σ).1 t
  · dsimp only
    simp_rw [raw_mount, W.gauge_bands i]
    have y := bandSum F S i w τ (a:=a) r C hC σ
    have e := congrArg (mount D.script (W.both i)) y
    rw [map_mul,map_sum] at e
    simp only [map_mul] at e
    exact e

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3700000 in
private lemma rows_fixed (A : D.script.R)
    {X : Gauge.Cell D.script w τ → D.script.R} (e : ∀ σ, X σ = A)
    (h : ∀ v : FinEmb D.K q, o5 v A)
    (hc : ∀ B, Commute (mount D.script W.probe B) A) :
    W.gauge.RowCert w τ X :=
  Gauge.RowCert.fixed A e (h w).1 (fun _ => (h _).2.2) (by
    intro r σ; rw [gauge_mount]; exact hc _)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3700000 in
private lemma rows_ride (hot : D.arena.Hot q)
    {P : Gauge.Cell D.script w τ → u.IndexBc → D.arena.Zone}
    {a : Gauge.Cell D.script w τ → F.PathsBc}
    (h : ∀ i, W.gauge.RowCert w τ (fun σ => W.raw F i (P σ i) (a σ i))) :
    W.gauge.RowCert w τ (fun σ => W.ride F l S σ.val (P σ) (a σ)) := by
  unfold ride
  induction wheelVBc u with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    refine rows_fixed W w τ (Op.gate ((permVBc D l τ)⁻¹)) (fun σ => ?_)
      (fun v => Pm D.script v _) (fun _ => qXI _)
    have e := D.arena.active_inertia _ hot.1 _ _ _ σ.property
    rw [permVBc,permVBc,D.arena.action_inertia _ hot.1 _ _ _ σ.property]
    split
    next hs => rw [ite_eq_left (e.mp hs)]
    next hs => rw [ite_eq_right (e.not.mp hs)]
  | cons i _ ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    refine Gauge.RowCert.mul ?_ ih
    unfold term
    refine Gauge.RowCert.mul (Gauge.RowCert.mul ?_ (h i)) ?_
    · exact rows_fixed W w τ _ (fun _ => rfl) (fun _ => (W.bend_robust ..).inverse)
        (W.probe_bend_inv l S i)
    · exact rows_fixed W w τ _ (fun _ => rfl) (W.bend_robust l S i) (W.probe_bend l S i)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3700000 in
lemma ram (hot : D.arena.Hot q) :
    GaugeBridgeVBc W F.arch l S (W.hub F l S) w := by
  let P (σ : D.script.Br) (X : D.script.R) :=
    CloseVBc W F.arch l S (W.hub F l S σ) X ∧ At (D.script.emb w σ) X ∧
    (¬ S.Involved w → X = W.hub F l S σ)
  have key (τ : D.script.Br) :
      ∃ X, (∀ σ, P σ.val (X σ)) ∧ W.gauge.RowCert w τ X := by
    choose a ha hm hb using fun i => W.raw_rows F S i w τ hot
    refine ⟨fun σ => W.ride F l S σ.val (fun i => S.z i σ.val) (fun i => a i σ),
      fun σ => ?_, W.rows_ride F l S w τ hot hb⟩
    have site := fun i => F.site_zBc S i σ.val
    exact ⟨W.close F l S _ _ site _, W.ride_at F l S _ _ _ site (fun i => hm i σ), fun hn =>
      congrArg _ (funext fun i => ha i hn σ)⟩
  obtain ⟨X,hX,c⟩ := Gauge.of_cells key
  exact ⟨X, fun σ => (hX σ).1, fun σ => (hX σ).2.1,
    fun hn => funext fun σ => (hX σ).2.2 hn, c⟩

end OAI.NumberTheory.RFS.Jets.WorkshopVBc
end
end

import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P03Matrices
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P05Ports
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P06Precision
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P057
-- SPDX-License-Identifier: Apache-2.0

/-! Choosing the spectator before any workshop or layout has been supplied. -/
noncomputable section
namespace ArenaTransport
open Filter OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2

abbrev Sizes := ℕ × ℕ
def Sizes.side (i : Sizes) := 2 ^ i.2
abbrev Sizes.Ix (i : Sizes) := Fin (Sizes.side i)

structure Source (S : NSA.Obj.{0}) (n : LH ℕ)
    (T : RankCircuits.NSA.Obj.{0}) (r : RH ℕ) where
  x : LG Sizes
  y : RG Sizes
  seed : L.Seed x
  law : L.law x = R.law y
  hs : L.Typed x S Sizes.Ix
  ht : R.Typed y T Sizes.Ix
  hn : L.Scalar x n Prod.fst
  hr : R.Scalar y r Prod.fst

namespace Source
variable {S : NSA.Obj.{0}} {n : LH ℕ}
variable {T : RankCircuits.NSA.Obj.{0}} {r : RH ℕ}
variable (u : Source S n T r)

include u in
theorem fits (a : RFS.Fits T r) : Fits S n := by
  constructor
  · apply ((L.Scalar.fixed u.x (1 : ℝ)).much u.hn.nreal).mpr
    rw [u.law]
    exact ((R.Scalar.fixed u.y (1 : ℝ)).much u.hr.nreal).mp a.large
  · rw [u.hs.card.nreal.log.much u.hn.nreal,u.law]
    exact (u.ht.card.nreal.log.much u.hr.nreal).mp a.small

theorem side : L.Scalar u.x (NSA.hcard S) Sizes.side := by
  simpa only [Sizes.Ix,Nat.card_fin] using u.hs.card

theorem rside : R.Scalar u.y (RankCircuits.NSA.hcard T) Sizes.side := by
  simpa only [Sizes.Ix,Nat.card_fin] using u.ht.card

include u in
theorem room (a : ∀ k : ℕ, r ^ k ≤ RankCircuits.NSA.hcard T) : Room S n := by
  constructor
  · obtain ⟨k,hk⟩ := L.scalar_realize u.x Prod.snd
    exact ⟨k,(u.side.eq (hk.map (fun e : ℕ => 2 ^ e))).mpr (.of_forall fun _ => rfl)⟩
  · intro k
    rw [(u.hn.map (fun t => t ^ k)).le u.side,u.law]
    exact ((u.hr.pow k).le u.rside).mp (a k)

include u in
theorem nonempty : Nonempty S := by
  obtain ⟨a,_⟩ := u.hs.realize (fun j => ⟨0,by unfold Sizes.side; positivity⟩)
  exact ⟨a⟩

open RankCircuits.NSA in
theorem copy {m r : RH ℕ} (d : ∃ k : RH ℕ, m = 2 ^ k) (a : RFS.Fits (HFin m) r)
    (b : ∀ k : ℕ, r ^ k ≤ hcard (HFin m)) :
    ∃ sp : Spectator, Nonempty (Source sp.S sp.n (HFin m) r) := by
  obtain ⟨k,rfl⟩ := d
  obtain ⟨y,h,k'⟩ := R.pair (germEquiv ℕ r) (germEquiv ℕ k)
  have hr : R.Scalar y r Prod.fst := h.symm
  have hk : R.Scalar y k Prod.snd := k'.symm
  have hm : R.Scalar y (2 ^ k) Sizes.side :=
    (R.Scalar.fixed y (2 : ℕ)).map₂ hk (fun i j => i ^ j)
  obtain ⟨x,seed,law⟩ := L.realize (R.law y)
  obtain ⟨n,hn⟩ := L.scalar_realize x Prod.fst
  obtain ⟨l,hl⟩ := L.scalar_realize x Sizes.side
  let s : Source (NSA.HFin l) n (HFin (2 ^ k)) r :=
    ⟨x,y,seed,law,hl.fin,hm.fin,hn,hr⟩
  exact ⟨⟨_,n,Jets.hidxHFin l,s.nonempty,s.fits a,s.room b⟩,⟨s⟩⟩

end Source
end ArenaTransport

end

/-! Replacing the given scalar spectator by a hyperfinite ordinal keeps
the two size bounds and provides the common source for all workshops. -/
noncomputable section
namespace ArenaTransport.Source
open OAI.NumberTheory RankCircuits NSA NSA.Pin21

theorem paired (sp : RFS.Spectator) :
    ∃ t : RFS.Spectator, t.n = sp.n ∧ hcard t.S = hcard sp.S ∧
      ∃ l : Conjectures.Bsd.ShaAvArenaV2.Spectator, Nonempty (Source l.S l.n t.S t.n) := by
  let m := hcard sp.S
  have hm : hcard (HFin m) = hcard sp.S := hcard_hFin _
  have hf : RFS.Fits (HFin m) sp.n := by
    refine ⟨sp.fits.large,?_⟩
    rw [hm]
    exact sp.fits.small
  have hr : RFS.Room (HFin m) sp.n := by
    constructor
    · rw [hm]
      exact sp.room.dyadic
    · rw [hm]
      exact sp.room.large
  have hn : Nonempty (HFin m) := sp.room.dyadic.hfin_ne
  exact ⟨⟨HFin m,sp.n,hr⟩,rfl,hm,copy sp.room.dyadic hf hr.large⟩

end ArenaTransport.Source

end

/-! Extend the common law to include a workshop port supplied on the right. -/
noncomputable section
namespace ArenaTransport
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas
variable {K I : Type} [Field K] {d : Scripts K}
variable {A : Obj.{0}} {B : RankCircuits.NSA.Obj.{0}}

structure Capture (c : Frame d I) (T : ℕ → Type)
    (p : HP d.S A) (q : RankCircuits.Pas.HP d.U B) where
  v : ∀ i, Port (c.Index i) (T (c.n i))
  left : L.PV c.x c.Index (fun i => T (c.n i)) p v
  right : ∀ {z}, c.Fits z → R.PV z c.Index (fun i => T (c.n i)) q (fun i => readPort (v i))

theorem finiteReadPort {S T : Type} [Finite S] [Finite T] :
    Finite (RankCircuits.Pas.Port S T) := by
  have := finitePort (S := S) (A := T)
  exact Finite.of_injective writePort (Function.LeftInverse.injective read_write)

theorem Source.capture (src : Source d.S d.n d.U d.r)
    (T : ℕ → Type) [∀ n, Finite (T n)]
    (l : L.Typed src.x A (fun i => T i.1)) (r : R.Typed src.y B (fun i => T i.1))
    (q : RankCircuits.Pas.HP d.U B) :
    ∃ (J : Type) (c : Frame d J) (y : RG J), L.law c.x = R.law y ∧ c.Fits y ∧
      ∃ p : HP d.S A, Nonempty (Capture c T p q) := by
  let U (i : Sizes) := RankCircuits.Pas.Port (Sizes.Ix i) (T i.1)
  let J := Σ i, U i
  have : ∀ i, Finite (U i) := fun _ => finiteReadPort
  obtain ⟨y,ey,vy⟩ := (src.ht.hp r).collect q
  have he : L.law src.x = (R.law y).map Sigma.fst := by
    rw [src.law,← R.law_map,ey]
  obtain ⟨x,_,h,e⟩ := L.extend _ _ src.seed he
  let v (j : J) := writePort j.2
  obtain ⟨p,hp⟩ := ((src.hs.hp l).refine e).realize v
  let c : Frame d J := {
    x := x, m := fun j => Sizes.side j.1, n := fun j => j.1.1
    hs := src.hs.refine e, hn := src.hn.refine e
    more := fun z => R.PV z (fun j : J => Sizes.Ix j.1) (fun j => T j.1.1) q
      (fun j => j.2) }
  exact ⟨J,c,y,h,⟨src.ht.refine ey,src.hr.refine ey,vy⟩,p,⟨⟨v,hp,fun a => a.extra⟩⟩⟩

end ArenaTransport

end

noncomputable section
namespace ArenaTransport.R
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RFS NSA ShelfModel NSA.Tiny Pas
open GermKit hiding G
variable {I K G : Type} [Field K] {x : RG I}
variable {S A : Obj.{0}} {T U : I → Type}

theorem MV.inflate {M : Op S K G} {v : ∀ i, Mat (T i) K G}
    {p : HP A S} {q : ∀ i, Port (U i) (T i)}
    (hs : Typed x S T) (ha : Typed x A U) (hp : PV x U T p q)
    (h : MV x T M v) : MV x U (Op.inflate p M) (fun i => (q i).infM (v i)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm (zm (zm zk ha.rep) hs.rep) hp.rep) h.rep)

theorem gauge {n r : Hy ℕ} {b : Hy K} {nv rv : I → ℕ} {bv : I → K}
    (hn : Scalar x n nv) (hb : Scalar x b bv) (hr : Scalar x r rv) :
    MV x (fun i => Fin (nv i)) (Gauge.Gmat n b r)
      (fun i => (Gauge.rows (bv i) (nv i) (rv i)).map (MonoidAlgebra.single (1 : Gate))) := by
  unfold Gauge.Gmat
  apply MV.ofMatrix (f := fun i => Gauge.rows (bv i) (nv i) (rv i)) hn.fin
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm (zm zk hb.rep) hn.rep) hr.rep)

end ArenaTransport.R

end

noncomputable section
namespace ArenaTransport.Picture
open Filter OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas
variable {I K : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {A : Obj.{0}} {A' : RankCircuits.NSA.Obj.{0}} {a : Fibres c A A'}
variable {p : HP d.S A} {q : RankCircuits.Pas.HP d.U A'}
variable (u : PortPair c.space a p q) {M : d.Lo} (t : Picture c M)

include u in
theorem onPort (h : Jets.OnPort p M) :
    t.Sends (fun B => ∃ C, RFS.Op.inflate q C = B) := by
  obtain ⟨N,e⟩ := h
  obtain ⟨z,f,hz⟩ := (a.left.op K Gate).collect N
  let w := c.pull f
  let r := u.pull f
  let b := a.pull f
  let v : ∀ j, Mat (b.T j) K Gate := fun j => j.2
  let k : Picture w (Op.inflate p N) := ⟨fun j => (r.v j).infM (v j),
    L.MV.inflate b.left w.hs r.left hz⟩
  apply Frame.Sends.pullback f
  apply (k.eq (t.pull f) e).mono
  intro y hy pair B hh
  obtain ⟨C,hC⟩ := ((b.right hy).op K RFS.Gate).realize (fun j => changeGate d.e (v j))
  refine ⟨C,pair _ B ?_ (hh.pull f rfl)⟩
  exact (R.MV.inflate (b.right hy) hy.hs (r.right hy) hC).change
    (.of_forall fun j => (changeGate.infM d.e (r.v j) (v j)).symm)

include u in
theorem plain [NumberField K] (h : Jets.Plain d.n p M) :
    t.Sends (fun B => (∃ C, RFS.Op.inflate q C = B) ∧
      RFS.Op.Pure B ∧ RFS.Op.Rat d.r B ∧ IsUnit B) :=
  (onPort u t h.onPort).both ((t.pure h.pure).both ((t.rat h.rat).both (t.unit h.unit)))

end ArenaTransport.Picture

end

/-! Paired operators on an arbitrary pair of fibres, including smaller
ports. Every pair on the full space supplies a picture with a named image. -/
noncomputable section
namespace ArenaTransport
open Filter OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas
variable {I J K : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {S A : Obj.{0}} {S' A' : RankCircuits.NSA.Obj.{0}}
variable {a : Fibres c S S'} {b : Fibres c A A'}

structure Operators (a : Fibres c S S') (M : Op S K Gate) (B : RFS.Op S' K RFS.Gate) where
  v : ∀ i, Mat (a.T i) K Gate
  left : L.MV c.x a.T M v
  right : ∀ {y}, c.Fits y → R.MV y a.T B (fun i => changeGate d.e (v i))

namespace Operators
variable {M N : Op S K Gate} {B C : RFS.Op S' K RFS.Gate}

def pull (p : Operators a M B) {f : J → I} {z : LG J} (e : lm f z = c.x) :
    Operators (a.pull e) M B :=
  ⟨fun j => p.v (f j),p.left.refine e,fun u => (p.right (u.project e)).refine rfl⟩

def inflate {p : HP A S} {q : RankCircuits.Pas.HP A' S'}
    (t : Operators a M B) (u : PortPair b a p q) :
    Operators b (Op.inflate p M) (RFS.Op.inflate q B) where
  v i := (u.v i).infM (t.v i)
  left := L.MV.inflate a.left b.left u.left t.left
  right h :=
    (R.MV.inflate (a.right h) (b.right h) (u.right h) (t.right h)).change
      (.of_forall fun i => (changeGate.infM d.e (u.v i) (t.v i)).symm)

def mul [HIdx S] [RankCircuits.NSA.HIdx S']
    [∀ i, Fintype (a.T i)] [∀ i, DecidableEq (a.T i)]
    (p : Operators a M B) (q : Operators a N C) :
    Operators a (M * N) (B * C) where
  v i := p.v i * q.v i
  left := L.MV.mul a.left p.left q.left
  right h :=
    (R.MV.mul (a.right h) (p.right h) (q.right h)).change
      (.of_forall fun i => (changeGate.mul d.e (p.v i) (q.v i)).symm)

variable {X : d.Lo} {Y : d.Hi}

def picture (p : Operators c.space X Y) : Picture c X := ⟨p.v,p.left⟩

theorem shows (p : Operators c.space X Y) {y : RG I} (h : c.Fits y) : p.picture.Shows y Y :=
  p.right h

def gate (c : Frame d I) (g : Gate) : Operators c.space (Op.gate g) (RFS.Op.gate (d.e g)) :=
  ⟨(Picture.gate c g).v,(Picture.gate c g).val,fun h => Picture.Shows.gate h g⟩

def gauge {n : LH ℕ} {m : RH ℕ} (v : Shared c n m) (b : K) (r : ℕ) :
    Operators v.fin (Gauge.Gmat n (NSA.std b) (NSA.std r))
      (RFS.Gauge.Gmat m (RankCircuits.NSA.std b) (RankCircuits.NSA.std r)) where
  v i := (Gauge.rows b (v.v i) r).map (MonoidAlgebra.single (1 : Gate))
  left := L.gauge v.left (L.Scalar.fixed c.x b) (L.Scalar.fixed c.x r)
  right {y} h :=
    (R.gauge (v.right h) (R.Scalar.fixed y b) (R.Scalar.fixed y r)).change
      (.of_forall fun i => (changeGate.ofMatrix d.e (Gauge.rows b (v.v i) r)).symm)

end Operators
end ArenaTransport

end

/-! Moving registers by a finitely supported permutation of the tape. -/
noncomputable section
namespace ArenaTransport
open OAI.NumberTheory
variable {A B : Type}

def readReg (r : Conjectures.Bsd.ShaAvArenaV2.Reg A) : RFS.Reg A := ⟨r.bits,r.code⟩
def writeReg (r : RFS.Reg A) : Conjectures.Bsd.ShaAvArenaV2.Reg A := ⟨r.bits,r.code⟩

theorem readReg_gate (r : RFS.Reg A) (g : Equiv.Perm A) :
    sameTape ((writeReg r).gate g) = r.gate g := rfl

theorem readReg_prod (r : RFS.Reg A) (s : RFS.Reg B) (h : Disjoint r.bits s.bits) :
    readReg ((writeReg r).prod (writeReg s) h) = r.prod s h := rfl

open OAI.NumberTheory.RFS

structure Carries (g : Gate) (r s : Reg A) : Prop where
  get : ∀ w, s (g w) = r w
  put : ∀ w a, g (r.put w a) = s.put (g w) a

namespace Carries
variable {r s t : Reg A} {p q : Reg B} {g h : Gate}

theorem trans (a : Carries g r s) (b : Carries h s t) : Carries (h * g) r t where
  get w := (b.get (g w)).trans (a.get w)
  put w z := by rw [Gate.mul_apply,Gate.mul_apply,a.put,b.put]

theorem prod (a : Carries g r s) (b : Carries g p q)
    (u : Disjoint r.bits p.bits) (v : Disjoint s.bits q.bits) :
    Carries g (r.prod p u) (s.prod q v) where
  get w := by rw [Reg.prod_apply,Reg.prod_apply,a.get,b.get]
  put w z := by rw [Reg.prod_put,Reg.prod_put,a.put,b.put]

theorem gate (a : Carries g r s) (f : Equiv.Perm A) :
    g * r.gate f * g⁻¹ = s.gate f := by
  apply Gate.ext
  intro w
  rw [Gate.mul_apply,Gate.mul_apply,Reg.gate_eq,Reg.gate_eq,a.put,← a.get,Gate.apply_inv_apply]

theorem commute (u : Disjoint r.bits p.bits) (w : TapeBits) (x : A) (y : B) :
    r.put (p.put w y) x = p.put (r.put w x) y := by
  apply (r.prod p u).eq_of_eq_and_out
  · rw [Reg.prod_apply,Reg.prod_apply,r.put_apply,p.put_disjoint u.symm,
      p.put_apply,r.put_disjoint u,r.put_apply,p.put_apply]
  · intro i hi
    simp only [Reg.prod_bits,Finset.mem_union,not_or] at hi
    rw [r.put_out _ _ hi.1,p.put_out _ _ hi.2,p.put_out _ _ hi.2,r.put_out _ _ hi.1]

def exchange (u : Disjoint r.bits s.bits) : Gate :=
  (r.prod s u).gate (Equiv.prodComm _ _)

theorem exchange_apply (u : Disjoint r.bits s.bits) (w : TapeBits) :
    exchange u w = r.put (s.put w (r w)) (s w) := by
  rw [exchange,Reg.gate_eq,Reg.prod_put,Reg.prod_apply]
  rfl

theorem across (u : Disjoint r.bits s.bits) : Carries (exchange u) r s where
  get w := by rw [exchange_apply,s.put_disjoint u.symm,s.put_apply]
  put w a := by
    rw [exchange_apply,exchange_apply,r.put_apply,s.put_disjoint u.symm,
      ← commute u w a a,r.put_put,← commute u,s.put_put]

theorem untouched (u : Disjoint r.bits s.bits) (v : Disjoint p.bits r.bits)
    (z : Disjoint p.bits s.bits) : Carries (exchange u) p p where
  get w := by rw [exchange_apply,p.put_disjoint v,p.put_disjoint z]
  put w a := by
    rw [exchange_apply,exchange_apply,r.put_disjoint v.symm,s.put_disjoint z.symm,
      ← commute z,← commute v]

end Carries
end ArenaTransport

end

/-!
Align the two spare registers even when they overlap. Exchange each
with a new register disjoint from both and from the two live registers.
-/
noncomputable section
namespace ArenaTransport
open OAI.NumberTheory.RFS
variable {A B C : Type}

theorem Carries.align (x y : Reg A) (p : Reg B) (q : Reg C)
    (hx : Disjoint x.bits (p.bits ∪ q.bits)) (hy : Disjoint y.bits (p.bits ∪ q.bits)) :
    ∃ g : Gate, Carries g x y ∧ Carries g p p ∧ Carries g q q := by
  obtain ⟨r,hr⟩ := Reg.exists_disjoint x.card_eq ((x.bits ∪ y.bits) ∪ (p.bits ∪ q.bits))
  rw [Finset.disjoint_union_right,Finset.disjoint_union_right,Finset.disjoint_union_right] at hr
  rw [Finset.disjoint_union_right] at hx hy
  let u := hr.1.1.symm
  let v := hr.1.2
  exact ⟨exchange v * exchange u,(across u).trans (across v),
    (untouched u hx.1.symm hr.2.1.symm).trans (untouched v hr.2.1.symm hy.1.symm),
    (untouched u hx.2.symm hr.2.2.symm).trans (untouched v hr.2.2.symm hy.2.symm)⟩

def rewire (g : Gate) : Conjectures.Bsd.ShaAvArenaV2.Gate ≃* Gate :=
  sameTape.trans (MulAut.conj g)

namespace Carries
variable {p q : Reg A} {r s : Reg B} {g : Gate}

theorem rewire_gate (a : Carries g p q) (f : Equiv.Perm A) :
    rewire g ((writeReg p).gate f) = q.gate f :=
  a.gate f

theorem rewire_prod (a : Carries g p q) (b : Carries g r s)
    (u : Disjoint p.bits r.bits) (v : Disjoint q.bits s.bits) (f : Equiv.Perm (A × B)) :
    rewire g (((writeReg p).prod (writeReg r) u).gate f) = (q.prod s v).gate f :=
  (a.prod b u v).gate f

theorem rewire_safe (a : Carries g p q) {t : Conjectures.Bsd.ShaAvArenaV2.Gate}
    (k : ∀ x, writeReg p (t x) = writeReg p x) :
    ∀ x, q (rewire g t x) = q x := by
  intro x
  change q (g (sameTape t (g⁻¹ x))) = q x
  rw [a.get]
  exact (k _).trans ((a.get (g⁻¹ x)).symm.trans (congrArg q (Gate.apply_inv_apply _ _)))

end Carries
end ArenaTransport

end

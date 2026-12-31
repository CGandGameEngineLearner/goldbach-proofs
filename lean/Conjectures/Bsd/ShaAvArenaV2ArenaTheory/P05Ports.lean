import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P04Costs
import Conjectures.Bsd.ShaAvJetsComplete.M12cWorkshop
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ArenaTransport.L
open Filter Conjectures.Bsd.ShaAvArenaV2 NSA ShelfModel Pas
open Conjectures.Bsd.ShaAvJetsComplete
open GermKit hiding G
variable {I : Type} {x : LG I} {S A B : Obj.{0}} {T U V : I → Type}

abbrev PV (x : LG I) (T U : I → Type) (p : HP S A) (v : ∀ i, Port (T i) (U i)) :=
  Val x p (T := fun i => Port (T i) (U i)) v

theorem Val.hval {n : Hy ℕ} {v : I → ℕ} {r : HFin n} {w : ∀ i, Fin (v i)}
    (hn : Scalar x n v) (h : Val x r (T := fun i => Fin (v i)) w) :
    Scalar x (NSA.hval r) (fun i => (w i).val) := by
  obtain ⟨s,a,rfl⟩ := g_surj _ x
  apply Scalar.of_germ
  exact JetsW3.hval_pay ((germEquiv ℕ).eq_symm_apply.mpr hn.germ) h.pay

theorem PV.fst (hs : Typed x S T) (ha : Typed x A U) :
    PV x (fun i => T i × U i) T (hpFst (A := S) (B := A)) (fun _ => Port.fst) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact JetsW3.hpFst_pay_at hs.germ ha.germ

theorem PV.snd (hs : Typed x S T) (ha : Typed x A U) :
    PV x (fun i => T i × U i) U (hpSnd (A := S) (B := A)) (fun _ => Port.snd) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact JetsW3.hpSnd_pay_at hs.germ ha.germ

variable {p : HP S A} {v : ∀ i, Port (T i) (U i)}
theorem PV.sub {q : HP A B} {w : ∀ i, Port (U i) (V i)}
    (hs : Typed x S T) (ha : Typed x A U) (hb : Typed x B V) (h : PV x T U p v)
    (k : PV x U V q w) : PV x T V (hpSub p q) (fun i => (v i).sub (w i)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  obtain ⟨r,t,u,g⟩ := JetsW3.hpSub_pay p q hs.germ ha.germ hb.germ h.pay k.pay
  exact u.trans ((pay_eq.mpr g).trans (pay_reidx r (fun t => (v (a t)).sub (w (a t)))))

theorem PV.get {b : S} {r : ∀ i, T i}
    (hs : Typed x S T) (ha : Typed x A U) (h : PV x T U p v) (hb : Val x b r) :
    Val x (p b) (T := U) (fun i => (v i).get (r i)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  exact OpAlg.hp_apply_pay hs.germ ha.germ h.pay hb.pay

end ArenaTransport.L

end

noncomputable section
namespace ArenaTransport.R
open Filter OAI.NumberTheory.RankCircuits NSA ShelfModel NSA.Tiny Pas
open GermKit hiding G
variable {I : Type} {x : RG I} {S A B : Obj.{0}} {T U V : I → Type}

abbrev PV (x : RG I) (T U : I → Type) (p : HP S A) (v : ∀ i, Port (T i) (U i)) :=
  Val x p (T := fun i => Port (T i) (U i)) v

theorem Typed.hp (h : Typed x S T) (k : Typed x A U) :
    Typed x (HP S A) (fun i => Port (T i) (U i)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Typed.of_rep
  exact zt (zm (zm zk h.rep) k.rep)

theorem PV.fst (hs : Typed x S T) (ha : Typed x A U) :
    PV x (fun i => T i × U i) T (hpFst (A := S) (B := A)) (fun _ => Port.fst) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm zk hs.rep) ha.rep)

theorem PV.snd (hs : Typed x S T) (ha : Typed x A U) :
    PV x (fun i => T i × U i) U (hpSnd (A := S) (B := A)) (fun _ => Port.snd) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm zk hs.rep) ha.rep)

variable {p : HP S A} {v : ∀ i, Port (T i) (U i)}
theorem PV.sub {q : HP A B} {w : ∀ i, Port (U i) (V i)}
    (hs : Typed x S T) (ha : Typed x A U) (hb : Typed x B V) (h : PV x T U p v)
    (k : PV x U V q w) : PV x T V (hpSub p q) (fun i => (v i).sub (w i)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm (zm (zm (zm zk hs.rep) ha.rep) hb.rep) h.rep) k.rep)

theorem PV.get {b : S} {r : ∀ i, T i}
    (hs : Typed x S T) (ha : Typed x A U) (h : PV x T U p v) (hb : Val x b r) :
    Val x (p b) (T := U) (fun i => (v i).get (r i)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact rep_ieval hs.rep ha.rep (zr (zm (zm (zm zk hs.rep) ha.rep) h.rep)) hb.rep

end ArenaTransport.R

end

/-! The two ports are represented by the same ordinary port over each state. -/
noncomputable section
namespace ArenaTransport
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas
variable {I J K : Type} [Field K] {d : Scripts K} (c : Frame d I)
variable {S A B : Obj.{0}} {S' A' B' : RankCircuits.NSA.Obj.{0}}

structure Shared (x : LH ℕ) (y : RH ℕ) where
  v : I → ℕ
  left : L.Scalar c.x x v
  right : ∀ {z}, c.Fits z → R.Scalar z y v

structure Fibres (S : Obj.{0}) (S' : RankCircuits.NSA.Obj.{0}) where
  T : I → Type
  left : L.Typed c.x S T
  right : ∀ {z}, c.Fits z → R.Typed z S' T

def Frame.size : Shared c d.n d.r := ⟨c.n,c.hn,fun h => h.hn⟩

def Frame.space : Fibres c d.S d.U := ⟨c.Index,c.hs,fun h => h.hs⟩

variable {c}
variable {n : LH ℕ} {m : RH ℕ}

theorem Frame.Fits.project {z : LG J} {f : J → I} {y : RG J}
    {e : lm f z = c.x} (h : (c.pull e).Fits y) (_ : lm f z = c.x) :
    c.Fits (rm f y) :=
  ⟨Eq.trans h.hs (R.map_comp c.Index f y).symm,
   Eq.trans h.hn (R.map_comp c.n f y).symm,h.extra⟩

def Shared.pull (a : Shared c n m) {z : LG J} {f : J → I} (e : lm f z = c.x) :
    Shared (c.pull e) n m :=
  ⟨fun j => a.v (f j),a.left.refine e,fun h => (a.right (h.project e)).refine rfl⟩

def Shared.reading (a : Shared c n m) : Reading c (fun _ _ => n) (fun _ _ => m) :=
  Reading.fixed a.left a.right

def Shared.fin (a : Shared c n m) : Fibres c (HFin n) (RankCircuits.NSA.HFin m) :=
  ⟨fun i => Fin (a.v i),a.left.fin,fun h => (a.right h).fin⟩

def Fibres.pull (a : Fibres c S S') {z : LG J} {f : J → I} (e : lm f z = c.x) :
    Fibres (c.pull e) S S' :=
  ⟨fun j => a.T (f j),a.left.refine e,fun h => (a.right (h.project e)).refine rfl⟩

def Fibres.prod (a : Fibres c S S') (b : Fibres c A A') :
    Fibres c (ProdObj S A) (RankCircuits.NSA.ProdObj S' A') :=
  ⟨fun i => a.T i × b.T i,a.left.prod b.left,fun h => (a.right h).prod (b.right h)⟩

structure PortPair (a : Fibres c S S') (b : Fibres c A A')
    (p : HP S A) (q : RankCircuits.Pas.HP S' A') where
  v : ∀ i, Port (a.T i) (b.T i)
  left : L.PV c.x a.T b.T p v
  right : ∀ {z}, c.Fits z → R.PV z a.T b.T q (fun i => readPort (v i))

namespace PortPair
variable {a : Fibres c S S'} {b : Fibres c A A'} {t : Fibres c B B'}
variable {p : HP S A} {q : RankCircuits.Pas.HP S' A'}

def pull (u : PortPair a b p q) {z : LG J} {f : J → I} (e : lm f z = c.x) :
    PortPair (a.pull e) (b.pull e) p q :=
  ⟨fun j => u.v (f j),u.left.refine e,fun h => (u.right (h.project e)).refine rfl⟩

def fst (a : Fibres c S S') (b : Fibres c A A') :
    PortPair (a.prod b) a hpFst RankCircuits.Pas.hpFst :=
  ⟨fun _ => Port.fst,L.PV.fst a.left b.left,fun h => R.PV.fst (a.right h) (b.right h)⟩

def snd (a : Fibres c S S') (b : Fibres c A A') :
    PortPair (a.prod b) b hpSnd RankCircuits.Pas.hpSnd :=
  ⟨fun _ => Port.snd,L.PV.snd a.left b.left,fun h => R.PV.snd (a.right h) (b.right h)⟩

def sub {r : HP A B} {s : RankCircuits.Pas.HP A' B'}
    (u : PortPair a b p q) (w : PortPair b t r s) :
    PortPair a t (hpSub p r) (RankCircuits.Pas.hpSub q s) :=
  ⟨fun i => (u.v i).sub (w.v i),L.PV.sub a.left b.left t.left u.left w.left,
    fun h => R.PV.sub (a.right h) (b.right h) (t.right h) (u.right h) (w.right h)⟩

end PortPair
end ArenaTransport

end

noncomputable section
namespace ArenaTransport.PortPair
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas
variable {I K : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {A : Obj.{0}} {A' : RankCircuits.NSA.Obj.{0}} {a : Fibres c A A'}
variable {p : HP d.S A} {q : RankCircuits.Pas.HP d.U A'}

def diag (u : PortPair c.space a p q) :
    Rule c (fun i j => p i = p j) (fun i j => q i = q j) where
  vals := fun i r s => (u.v i).get r = (u.v i).get s
  left {_ _ _} e {_ _ _ _} h k :=
    (L.PV.get (c.hs.refine e) (a.left.refine e) (u.left.refine e) h).eq (L.PV.get (c.hs.refine e) (a.left.refine e) (u.left.refine e) k)
  right {_ _ _} f {_ _ _ _} h k :=
    (R.PV.get (f.hs.refine rfl) ((a.right f).refine rfl) ((u.right f).refine rfl) h).eq (R.PV.get (f.hs.refine rfl) ((a.right f).refine rfl) ((u.right f).refine rfl) k)

variable {n : LH ℕ} {m : RH ℕ} {r : HP d.S (HFin n)} {s : RankCircuits.Pas.HP d.U (RankCircuits.NSA.HFin m)}

def first {t : Shared c n m} (u : PortPair c.space t.fin r s) :
    Reading c (fun i _ => hval (r i)) (fun i _ => RankCircuits.NSA.hval (s i)) where
  vals := fun i a _ => ((u.v i).get a).val
  left {_ _ _} e {_ _ _ _} h _ :=
    L.Val.hval (t.left.refine e) (L.PV.get (c.hs.refine e)
      (t.fin.left.refine e) (u.left.refine e) h)
  right {_ _ _} f {_ _ _ _} h _ :=
    R.Val.hval ((t.right f).refine rfl) (R.PV.get (f.hs.refine rfl)
      ((t.fin.right f).refine rfl) ((u.right f).refine rfl) h)

end ArenaTransport.PortPair

end

noncomputable section
namespace ArenaTransport
variable {I : Type}

namespace L
open Conjectures.Bsd.ShaAvArenaV2 NSA Pas ShelfModel
open Conjectures.Bsd.ShaAvJetsComplete
open GermKit hiding G
variable {x : LG I} {S A B : Obj.{0}} {T U V : I → Type}

theorem PV.pair {p : HP S A} {q : HP S B} {v : ∀ i, Port (T i) (U i)}
    {w : ∀ i, Port (T i) (V i)} (ho : hpOrth p q) (ht : ∀ i, (v i).Orth (w i))
    (hs : Typed x S T) (ha : Typed x A U) (hb : Typed x B V)
    (h : PV x T U p v) (k : PV x T V q w) :
    PV x T (fun i => U i × V i) (hpPair p q ho) (fun i => (v i).pair (w i) (ht i)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  obtain ⟨r,_,e⟩ := JetsW3.hpPair_pay_at p q ho hs.germ ha.germ hb.germ h.pay k.pay
  exact e.trans (pay_reidx r (fun t => (v (a t)).pair (w (a t)) (ht (a t))))
end L

namespace R
open OAI.NumberTheory.RankCircuits NSA ShelfModel NSA.Tiny Pas
open GermKit hiding G
variable {x : RG I} {S A B : Obj.{0}} {T U V : I → Type}

theorem PV.pair {p : HP S A} {q : HP S B} {v : ∀ i, Port (T i) (U i)}
    {w : ∀ i, Port (T i) (V i)} (ho : hpOrth p q) (ht : ∀ i, (v i).Orth (w i))
    (hs : Typed x S T) (ha : Typed x A U) (hb : Typed x B V)
    (h : PV x T U p v) (k : PV x T V q w) :
    PV x T (fun i => U i × V i) (hpPair p q ho) (fun i => (v i).pair (w i) (ht i)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zv (Γ := ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) ×
             Port ρ.1.1.2 ρ.1.2) × Port ρ.1.1.1.2 ρ.1.2))
    (P := fun ρ => ρ.1.2.Orth ρ.2) (y := fun i => ht (a i))
    (zm (zm (zm (zm (zm zk hs.rep) ha.rep) hb.rep) h.rep) k.rep))
end R

namespace PortPair
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas
variable {K : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {S A B : Obj.{0}} {S' A' B' : RankCircuits.NSA.Obj.{0}}
variable {a : Fibres c S S'} {b : Fibres c A A'} {t : Fibres c B B'}

def pair {p : HP S A} {q : RankCircuits.Pas.HP S' A'}
    {r : HP S B} {s : RankCircuits.Pas.HP S' B'}
    (u : PortPair a b p q) (w : PortPair a t r s)
    (lo : hpOrth p r) (hi : RankCircuits.Pas.hpOrth q s)
    (ht : ∀ i, (u.v i).Orth (w.v i)) :
    PortPair a (b.prod t) (hpPair p r lo) (RankCircuits.Pas.hpPair q s hi) :=
  ⟨fun i => (u.v i).pair (w.v i) (ht i),
    L.PV.pair lo ht a.left b.left t.left u.left w.left,
    fun h => R.PV.pair (v := fun i => readPort (u.v i)) (w := fun i => readPort (w.v i)) hi (fun i => ⟨(ht i).free,(ht i).other,(ht i).put⟩)
      (a.right h) (b.right h) (t.right h) (u.right h) (w.right h)⟩

end PortPair
end ArenaTransport

end

/-! Evaluating an internal construction given by a choice of common stage. -/
noncomputable section
namespace ArenaTransport.L
open Conjectures.Bsd.ShaAvArenaV2 NSA ShelfModel GermKit
variable {I α β γ : Type} {x : LG I} {A : Obj.{0}} {j : Stage}
variable {a : Hy α} {b : Hy β} {d : Hy γ} {v : I → α} {w : I → β} {u : I → γ}

theorem from_pay {T : I → Type} {m : G D} {e : tok m = A.token}
    {z : ∀ i, T i} (h : m = G.map (fun i => D.mk (T i) (z i)) x) :
    Val x (fromPayload A m e) z :=
  (congrArg Subtype.val (A.store.apply_symm_apply ⟨m,e⟩)).trans h

theorem single {T : α → Type} (r : ∀ n, T n)
    (ha : Scalar x a v) {f : Sample → α} (hf : g j f = germEquiv α a) :
    pay j (fun i => r (f i)) = G.map (fun i => D.mk (T (v i)) (r (v i))) x :=
  (congrArg (G.map (fun n => D.mk (T n) (r n))) (hf.trans ha)).trans (map_comp ..)

theorem double {T : α → β → Type} (r : ∀ n m, T n m)
    (ha : Scalar x a v) (hb : Scalar x b w)
    {f : Sample → α} {g' : Sample → β} (hf : g j f = germEquiv α a)
    (hg : g j g' = germEquiv β b) :
    pay j (fun i => r (f i) (g' i)) =
      G.map (fun i => D.mk (T (v i) (w i)) (r (v i) (w i))) x :=
  (congrArg₂ (G.map₂ (fun n m => D.mk (T n m) (r n m))) (hf.trans ha) (hg.trans hb)).trans
    (map₂_comp ..)

theorem triple {T : α → β → γ → Type} (r : ∀ n m l, T n m l)
    (ha : Scalar x a v) (hb : Scalar x b w) (hd : Scalar x d u)
    {f : Sample → α} {g' : Sample → β} {h' : Sample → γ} (hf : g j f = germEquiv α a)
    (hg : g j g' = germEquiv β b) (hh : g j h' = germEquiv γ d) :
    pay j (fun i => r (f i) (g' i) (h' i)) =
      G.map (fun i => D.mk (T (v i) (w i) (u i)) (r (v i) (w i) (u i))) x := by
  have e : g j (fun i => (f i,g' i)) = G.map (fun i => (v i,w i)) x :=
    (congrArg₂ (G.map₂ Prod.mk) (hf.trans ha) (hg.trans hb)).trans (map₂_comp ..)
  exact (congrArg₂ (G.map₂ (fun p : α × β => fun n => D.mk (T p.1 p.2 n) (r p.1 p.2 n)))
    e (hh.trans hd)).trans (map₂_comp ..)

end ArenaTransport.L

end

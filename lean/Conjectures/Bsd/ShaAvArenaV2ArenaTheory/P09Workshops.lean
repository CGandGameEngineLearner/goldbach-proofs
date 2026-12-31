import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P07Spectators
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P03Matrices
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P06Precision
import Conjectures.Bsd.ShaFinitenessNumberField.Part012
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ArenaTransport
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
variable {u : ParamV} {M : Type} (sp : Spectator) (D : RFS.ActDataV u) (l : RFS.LayoutV u M)

abbrev issued : ActDataV u :=
  { sp with K := D.K, nf := D.nf, gal := D.gal, arena := D.arena }

abbrev layout : LayoutV u M := ⟨writeReg l.y,writeReg l.mark,l.disj⟩

theorem matching :
    ∃ g : RFS.Gate, Carries g (readReg (layout l).dummy) l.dummy ∧
      Carries g l.y l.y ∧ Carries g l.mark l.mark :=
  Carries.align (readReg (layout l).dummy) l.dummy l.y l.mark
    (layout l).dummy_disjoint l.dummy_disjoint

def wire : Gate ≃* RFS.Gate := rewire (matching l).choose

abbrev scripts : Scripts D.K where
  S := sp.S
  U := D.S
  ls := sp.idx
  rs := D.idx
  n := sp.n
  r := D.n
  e := wire l

theorem wire_safe : ∀ g ∈ (layout l).safe, wire l g ∈ l.safe :=
  fun _ h => (matching l).choose_spec.2.2.rewire_safe h

theorem wire_shift (f : M → pΓ u) :
    wire l ((layout l).shift f) = l.shift f := by
  let a := (matching l).choose_spec.2
  unfold LayoutV.shift RFS.LayoutV.shift
  exact a.1.rewire_prod a.2 l.disj l.disj _

theorem wire_perm (f : Equiv.Perm (pΓ u)) :
    wire l ((layout l).perm f) = l.perm f :=
  (matching l).choose_spec.2.1.rewire_gate f

theorem wire_dummy :
    wire l (layout l).dummyGate = l.dummyGate := by
  let a := (matching l).choose_spec
  exact a.1.rewire_prod a.2.1 (layout l).dummy_disjoint_y l.dummy_disjoint_y (Equiv.prodComm _ _)

theorem wire_permV (σ : D.script.Br) :
    wire l (Jets.permV (issued sp D) (layout l) σ) = RFS.Jets.permV D l σ := by
  classical
  unfold Jets.permV RFS.Jets.permV
  dsimp only [issued]
  split
  · exact wire_perm l _
  · exact wire_dummy l

theorem wire_gates {d : ℕ} (hd : d ∣ u.D) (β : M → ℤ) (q : pGrid u d) :
    wire l (Jets.gatesV D.arena (layout l) hd β q) = RFS.Jets.gatesV D.arena l hd β q :=
  wire_shift l _

end ArenaTransport

end

noncomputable section
namespace ArenaTransport.R
open OAI.NumberTheory.RankCircuits NSA ShelfModel NSA.Tiny NSA.Pin21
open GermKit hiding G
variable {I : Type} {x : RG I} {n : Hy ℕ} {v : I → ℕ}

theorem natRep {j : Stage} {q : Sample → ℕ} {A : Obj.{0}}
    (k : Rep j n q) {d : Image (ad start n) A} (f : ∀ t, d.ty t) :
    Rep j (d.pick f) (α := fun t => d.ty ⟨(),q t⟩) (fun t => f ⟨(),q t⟩) :=
  zr (zm zk k)

theorem natValue {A : Obj.{0}} (k : Scalar x n v)
    {d : Image (ad start n) A} (f : ∀ t, d.ty t) :
    ArenaTransport.R.Val x (d.pick f) (T := fun i => d.ty ⟨(),v i⟩)
      (fun i => f ⟨(),v i⟩) := by
  obtain ⟨j,g,rfl⟩ := g_surj _ x
  apply ArenaTransport.R.Val.of_rep
  exact natRep k.rep f

theorem natType (k : Scalar x n v) (T : ((_ : Unit) × ℕ) → Type) :
    Typed x (obj (ad start n) T) (fun i => T ⟨(),v i⟩) := by
  obtain ⟨j,g,rfl⟩ := g_surj _ x
  apply Typed.of_rep
  exact zt (zm zk k.rep)

end ArenaTransport.R

end

noncomputable section
namespace ArenaTransport.R
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RFS NSA ShelfModel NSA.Tiny Pas Jets
open NSA.Pin21 hiding Val
open GermKit hiding G
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (pGrid)
open Conjectures.Bsd.ShaAvArenaV2.Jets (CoordV)
variable {I : Type} {x : RG I} {n : Hy ℕ} {v : I → ℕ}
variable (h : Scalar x n v) (u : ParamV) (s : ℝ)
include h

theorem Scalar.dy (b : ℝ) :
    Scalar x (dyLen n b) (fun i => upDy (v i * b)) := by
  obtain ⟨j,f,rfl⟩ := g_surj _ x
  apply Scalar.of_rep
  unfold dyLen
  exact natRep h.rep (d := im (ad start n) (NSA.fixed ℕ)) (fun ρ => upDy ((ρ.2 : ℝ) * b))

theorem Scalar.pJ (i : u.Index) :
    Scalar x (u.j n s i) (fun a => jStdV u (v a) s i) :=
  h.dy _

theorem Scalar.pK :
    Scalar x (u.k n s) (fun a => kStdV u (v a) s) :=
  h.dy _

theorem Scalar.coord (d : ℕ) :
    Typed x (HCoordV u d n) (fun a => CoordV u d (v a)) :=
  (fixed_typed x (pGrid u d)).prod ((h.pow (u.dim + 1)).fin.prod h.fin)

theorem Scalar.pool :
    Typed x (PoolV u n s) (fun a => PoolStdV u (v a) s) := by
  exact natType h (fun ρ => PoolStdV u ρ.2 s)

theorem Scalar.port (i : u.Index) :
    PV x (fun a => PoolStdV u (v a) s) (fun a => RelayV u (v a) s i) (PoolV.port u n s i)
      (fun a => Port.coord (RelayV u (v a) s) i) := by
  unfold PoolV.port
  exact natValue h (d := imB1 (adB1 start n) (HP (PoolV u n s) (StationV u n s i)))
    (fun ρ => Port.coord (RelayV u ρ.2 s) i)

end ArenaTransport.R

end

noncomputable section
namespace ArenaTransport
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas Jets
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
variable {I K : Type} [Field K] {d : Scripts K} {c : Frame d I}
variable {n : LH ℕ} {m : RH ℕ}

def Fibres.fixed (c : Frame d I) (A : Type) :
    Fibres c (NSA.fixed A) (RankCircuits.NSA.fixed A) :=
  ⟨fun _ => A,L.fixed_typed c.x A,fun _ => R.fixed_typed _ A⟩

namespace Shared
variable (v : Shared c n m) (u : ParamV) (s : ℝ)

def power (k : ℕ) : Shared c (hyMap (fun i => i^k) n) (m^k) :=
  ⟨fun i => v.v i ^ k,v.left.map (fun i => i ^ k),fun h => (v.right h).pow k⟩

def coord (k : ℕ) : Fibres c (HCoordV u k n) (RFS.Jets.HCoordV u k m) :=
  ⟨fun i => CoordV u k (v.v i),v.left.coord u k,fun h => (v.right h).coord u k⟩

def lengthAt (i : pIndex u) : Shared c (pJ u n s i) (u.j m s i) :=
  ⟨fun a => jStdV u (v.v a) s i,v.left.pJ u s i,fun h => (v.right h).pJ u s i⟩

def probe : Shared c (pK u n s) (u.k m s) :=
  ⟨fun a => kStdV u (v.v a) s,v.left.pK u s,fun h => (v.right h).pK u s⟩

def pool : Fibres c (PoolV u n s) (RFS.Jets.PoolV u m s) :=
  ⟨fun i => PoolStdV u (v.v i) s,v.left.pool u s,fun h => (v.right h).pool u s⟩

def station (i : pIndex u) : Fibres c (StationV u n s i) (RFS.Jets.StationV u m s i) :=
  (v.lengthAt u s i).coord u (pLvl u i)

def atPort (i : pIndex u) : PortPair (v.pool u s) (v.station u s i)
    (PoolV.port u n s i) (RFS.Jets.PoolV.port u m s i) :=
  ⟨fun j => Port.coord (RelayV u (v.v j) s) i,v.left.port u s i,fun h => (v.right h).port u s i⟩

end Shared
end ArenaTransport

end

noncomputable section
namespace ArenaTransport
open OAI.NumberTheory
variable {I : Type}
namespace R
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RFS NSA ShelfModel NSA.Tiny Pas
open GermKit hiding G
variable {x : RG I} {A : Obj.{0}} {S : I → Type} {k h : Hy ℕ} {m g : I → ℕ}

theorem Scalar.nceil {a : Hy ℝ} {v : I → ℝ} (h : Scalar x a v) :
    Scalar x (hnceil a) (fun i => ⌈v i⌉₊) := by
  obtain ⟨j,f,rfl⟩ := g_surj _ x
  apply Scalar.of_rep
  exact zr (zm zk h.rep)

theorem Scalar.band (hk : Scalar x k m) (s : ℝ) :
    Scalar x (Jets.band k s) (fun i => ⌈20 * s * (m i : ℝ)⌉₊) :=
  (((Scalar.fixed x (20 : ℝ)).mul (Scalar.fixed x s)).mul hk.nreal).nceil

theorem PV.lowRows {p : HP A (HFin k)} {q : ∀ i, Port (S i) (Fin (m i))}
    (hs : Typed x A S) (hk : Scalar x k m) (hh : Scalar x h g)
    (hp : PV x S (fun i => Fin (m i)) p q) :
    Val x (Jets.Y8 p h) (T := fun i => S i → Prop) (fun i a => g i ≤ ((q i).get a).val) := by
  obtain ⟨j,f,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm (zm (zm zk hs.rep) hh.rep) hk.rep) hp.rep)
end R

open Conjectures.Bsd.ShaAvArenaV2 NSA Pas
variable {K : Type} [Field K] {d : Scripts K} {c : Frame d I}

def Shared.band {n : LH ℕ} {m : RH ℕ} (v : Shared c n m) (s : ℝ) :
    Shared c (Jets.band n s) (RFS.Jets.band m s) :=
  ⟨fun i => ⌈20 * s * (v.v i : ℝ)⌉₊,v.left.band s,fun h => (v.right h).band s⟩

open Classical in
theorem changeGate.mask {T : Type} [DecidableEq T] (e : Gate ≃* RFS.Gate) (q : T → Prop) :
    changeGate e (Matrix.diagonal fun i => if q i then (1 : MonoidAlgebra K Gate) else 0) =
    Matrix.diagonal fun i => if q i then 1 else 0 := by
  rw [changeGate.diagonal]
  congr 1
  funext i
  split <;> simp

open Classical in
def Operators.lowRows {n a : LH ℕ} {m b : RH ℕ} {v : Shared c n m}
    {p : HP d.S (HFin n)} {q : RankCircuits.Pas.HP d.U (RankCircuits.NSA.HFin m)}
    (u : PortPair c.space v.fin p q) (w : Shared c a b) :
    Operators c.space (Op.mask (Jets.lowRows p a)) (RFS.Op.mask (RFS.Jets.Y8 q b)) where
  v i := Matrix.diagonal (n := c.Index i) (fun r => if L.rowCut (u.v i) (w.v i) r then 1 else 0)
  left := L.MV.mask c.hs (L.PV.lowRows c.hs v.left w.left u.left)
  right h := (R.MV.mask h.hs (R.PV.lowRows h.hs (v.right h) (w.right h) (u.right h))).change
    (.of_forall fun i => (changeGate.mask (K := K) (T := c.Index i) d.e (L.rowCut (u.v i) (w.v i))).symm)

end ArenaTransport

end

noncomputable section
namespace ArenaTransport
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas Jets
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
variable {I J : Type} {u : ParamV} {M : Type} {s : ℝ} {sp : Spectator}
variable {D : RFS.ActDataV u} {l : RFS.LayoutV u M}

structure Session (c : Frame (scripts sp D l) I) (V : WorkshopV (issued sp D) s)
    (W : RFS.Jets.WorkshopV D s) where
  port : PortPair c.space ((c.size.pool u s).prod (c.size.probe u s).fin) V.port W.port

namespace Session
variable {c : Frame (scripts sp D l) I} {V : WorkshopV (issued sp D) s}
variable {W : RFS.Jets.WorkshopV D s} (h : Session c V W)

def pull {z : LG J} {f : J → I} (e : lm f z = c.x) : Session (c.pull e) V W :=
  ⟨h.port.pull e⟩

def pool : PortPair c.space (c.size.pool u s) V.pool W.pool :=
  h.port.sub (PortPair.fst (c.size.pool u s) (c.size.probe u s).fin)

def probe : PortPair c.space (c.size.probe u s).fin V.probe W.probe :=
  h.port.sub (PortPair.snd (c.size.pool u s) (c.size.probe u s).fin)

def station (i : pIndex u) : PortPair c.space (c.size.station u s i) (V.station i) (W.station i) :=
  h.pool.sub (c.size.atPort u s i)

def fl : PortPair c.space (c.size.lengthAt u s none).fin V.fl W.fl := by
  let j := c.size.lengthAt u s none
  let r := (j.power (u.dim+1)).fin
  let p := PortPair.snd (Fibres.fixed c (pGrid u (pLvl u none))) (r.prod j.fin)
  exact (h.station none).sub (p.sub (PortPair.snd r j.fin))

def both (i : pIndex u) :
    PortPair c.space ((c.size.station u s i).prod (c.size.probe u s).fin) (V.both i) (W.both i) :=
  (h.station i).pair h.probe (V.orth_probe i) (W.orth_probe i)
    (fun a => (Port.fst_orth_snd.sub_left (Port.coord (RelayV u (c.n a) s) i)).inside (h.port.v a))

def gauge (r : ℕ) (σ : D.script.Br) :
    Operators c.space (V.gauge.G r σ) (W.gauge.G r σ) :=
  (Operators.gauge (c.size.probe u s) (V.gauge.h σ) r).inflate h.probe

def shape (u : ParamV) (s : ℝ) (k : ℕ) := PoolStdV u k s × Fin (kStdV u k s)

theorem start (l : RFS.LayoutV u M) (src : Source sp.S sp.n D.S D.n)
    (W : RFS.Jets.WorkshopV D s) :
    ∃ (I : Type) (c : Frame (scripts sp D l) I) (y : RG I),
      L.law c.x = R.law y ∧ c.Fits y ∧ ∃ V, Nonempty (Session c V W) := by
  have : ∀ k, Finite (shape u s k) := fun k => by unfold shape; infer_instance
  obtain ⟨I,c,y,ey,hy,p,⟨k⟩⟩ := Source.capture (d := scripts sp D l) src (shape u s)
    ((src.hn.pool u s).prod (src.hn.pK u s).fin)
    ((src.hr.pool u s).prod (src.hr.pK u s).fin) W.port
  exact ⟨I,c,y,ey,hy,⟨W.pos,p⟩,⟨⟨⟨k.v,k.left,k.right⟩⟩⟩⟩

end Session
end ArenaTransport

end

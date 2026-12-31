import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P09Workshops
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P07Spectators
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P06Precision
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P08Families
import Conjectures.Bsd.ShaFinitenessNumberField.Part012
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ArenaTransport.R
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RFS NSA ShelfModel NSA.Tiny Pas Jets
open NSA.Pin21 hiding Val
open GermKit hiding G
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2.Jets (CoordV)
variable {I : Type} {x : RG I} {n m : Hy ℕ} {v w : I → ℕ}
variable {u : ParamV} {K : Amb}

theorem MV.control {S : Obj.{0}} [HIdx S] {T : I → Type} [∀ i, DecidableEq (T i)]
    {F G : Type} [Field F] [Group G] {p : Arr S (fixed G)} {q : ∀ i, T i → G}
    (hs : Typed x S T) (hp : Val x p (T := fun i => T i → G) q) :
    MV x T (Op.control (K := F) p)
      (fun i => Matrix.diagonal (fun r : T i => MonoidAlgebra.single (q i r) (1 : F))) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm (zm zk hs.rep) hs.idxD.rep) hp.rep)

open Classical in
theorem twist (K : Amb) (h : Scalar x n v) (d : ℕ) [NeZero d] (f : u.Grid d → Gate) :
    MV x (fun i => CoordV u d (v i)) (twistV (K := K) u d n f)
      (fun i => Matrix.diagonal (fun r : CoordV u d (v i) => MonoidAlgebra.single (f r.1) (1 : K))) := by
  unfold twistV
  apply MV.control (q := fun _ c => f c.1) (h.coord u d)
  exact natValue h (d := imB1 (adB1 start n) (Arr (HCoordV u d n) (fixed Gate)))
    (fun ρ => fun c : CoordV u d ρ.2 => f c.1)

variable [NumberField K] [IsGalois ℚ K] {B : Conjectures.Bsd.ShaAvArenaV2.ArenaV u K}
variable (J : ArchKitV B)

theorem tor (h : Scalar x n v) (d : ℕ) (t : u.Γ) :
    MV x (fun i => CoordV u d (v i)) (J.torOp d n t)
      (fun i => (J.tor d (v i) t).map (MonoidAlgebra.single (1 : Gate))) := by
  unfold ArchKitV.torOp
  apply MV.ofMatrix (f := fun i => J.tor d (v i) t) (h.coord u d)
  exact natValue h (d := imB1 (adB1 start n) (HMatrix (HCoordV u d n) (HCoordV u d n) K))
    (fun ρ => J.tor d ρ.2 t)

theorem formal (h : Scalar x n v) (k : Scalar x m w) (d : ℕ) (e : Fin u.dim) :
    MV x (fun i => CoordV u d (v i) × Fin (w i)) (J.formalOp d n m e)
      (fun i => (J.formal d (v i) (w i) e).map (MonoidAlgebra.single (1 : Gate))) := by
  unfold ArchKitV.formalOp
  apply MV.ofMatrix (f := fun i => J.formal d (v i) (w i) e) ((h.coord u d).prod k.fin)
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm zk h.rep) k.rep)

end ArenaTransport.R

end

noncomputable section
namespace ArenaTransport.Operators
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas Jets
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
variable {I : Type} {K : Amb} {d : Scripts K} {c : Frame d I}
variable {n r : LH ℕ} {m k : RH ℕ} {u : ParamV}

open Classical in
def twist (v : Shared c n m) {t : ℕ} [NeZero t] (f : pGrid u t → Gate)
    (g : u.Grid t → RFS.Gate) (e : ∀ a, d.e (f a) = g a) :
    Operators (v.coord u t) (twistV u t n f) (RFS.Jets.twistV u t m g) where
  v i := Matrix.diagonal (n := CoordV u t (v.v i)) (fun a : CoordV u t (v.v i) => MonoidAlgebra.single (f a.1) (1 : K))
  left := L.twist K v.left t f
  right h := by
    apply (R.twist K (v.right h) t g).change
    refine .of_forall fun i => ?_
    have hh := changeGate.control d.e (fun a : CoordV u t (v.v i) => f a.1) (fun _ => (1 : K))
    simp only [e] at hh
    exact hh.symm

variable [NumberField K] [IsGalois ℚ K] {B : ArenaV u K} (J : ArchKitV B)

def tor (v : Shared c n m) (t : ℕ) (a : pΓ u) :
    Operators (v.coord u t) (J.torOp t n a) (RFS.Jets.ArchKitV.torOp J t m a) where
  v i := (J.tor t (v.v i) a).map (MonoidAlgebra.single (1 : Gate))
  left := L.tor J v.left t a
  right h := (R.tor J (v.right h) t a).change
    (.of_forall fun i => (changeGate.ofMatrix d.e (J.tor t (v.v i) a)).symm)

def formal (v : Shared c n m) (w : Shared c r k) (t : ℕ) (e : Fin u.dim) :
    Operators ((v.coord u t).prod w.fin) (J.formalOp t n r e)
      (RFS.Jets.ArchKitV.formalOp J t m k e) where
  v i := (J.formal t (v.v i) (w.v i) e).map (MonoidAlgebra.single (1 : Gate))
  left := L.formal J v.left w.left t e
  right h := (R.formal J (v.right h) (w.right h) t e).change
    (.of_forall fun i => (changeGate.ofMatrix d.e (J.formal t (v.v i) (w.v i) e)).symm)

end ArenaTransport.Operators

end

noncomputable section
namespace ArenaTransport.Operators
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas Jets
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
variable {I : Type} {K : Amb} {d : Scripts K} {c : Frame d I}
variable {n r : LH ℕ} {m k : RH ℕ} {u : ParamV}
variable [NumberField K] [IsGalois ℚ K] {B : ArenaV u K} (J : ArchKitV B)

def torTest (v : Shared c n m) (t : ℕ) [NeZero t] (a : pΓ u)
    (f : pGrid u t → Gate) (g : u.Grid t → RFS.Gate) (e : ∀ x, d.e (f x) = g x) :
    Operators (v.coord u t) (J.torTest t n a f) (RFS.Jets.ArchKitV.torTest J t m a g) := by
  classical
  let : HIdx (HCoordV u t n) := hidxProd (hidxFixed (pGrid u t))
    (hidxProd (hidxHFin (hyMap (fun b => b ^ (u.dim + 1)) n)) (hidxHFin n))
  let : ∀ i, Fintype ((v.coord u t).T i) :=
    fun i => inferInstanceAs (Fintype (CoordV u t (v.v i)))
  let : ∀ i, DecidableEq ((v.coord u t).T i) :=
    fun i => inferInstanceAs (DecidableEq (CoordV u t (v.v i)))
  have h : ∀ x, d.e (f⁻¹ x) = g⁻¹ x := fun x => (map_inv d.e _).trans (congrArg Inv.inv (e x))
  exact ((twist v f⁻¹ g⁻¹ h).mul (tor J v t a)).mul (twist v f g e)

def formalTest (v : Shared c n m) (w : Shared c r k) (t : ℕ) [NeZero t] (a : Fin u.dim)
    (f : pGrid u t → Gate) (g : u.Grid t → RFS.Gate) (e : ∀ x, d.e (f x) = g x) :
    Operators ((v.coord u t).prod w.fin) (J.formalTest t n r a f)
      (RFS.Jets.ArchKitV.formalTest J t m k a g) := by
  classical
  let : HIdx (ProdObj (HCoordV u t n) (HFin r)) :=
    hidxProd (hidxProd (hidxFixed (pGrid u t))
      (hidxProd (hidxHFin (hyMap (fun b => b ^ (u.dim + 1)) n)) (hidxHFin n))) (hidxHFin r)
  let : ∀ i, Fintype (((v.coord u t).prod w.fin).T i) :=
    fun i => inferInstanceAs (Fintype (CoordV u t (v.v i) × Fin (w.v i)))
  let : ∀ i, DecidableEq (((v.coord u t).prod w.fin).T i) :=
    fun i => inferInstanceAs (DecidableEq (CoordV u t (v.v i) × Fin (w.v i)))
  have h : ∀ x, d.e (f⁻¹ x) = g⁻¹ x := fun x => (map_inv d.e _).trans (congrArg Inv.inv (e x))
  let p := PortPair.fst (v.coord u t) w.fin
  exact (((twist v f⁻¹ g⁻¹ h).inflate p).mul (formal J v w t a)).mul ((twist v f g e).inflate p)

end ArenaTransport.Operators

end

noncomputable section
namespace ArenaTransport.Picture
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas
open Conjectures.Bsd.ShaAvCoarseV1 (FinEmb)
variable {K I : Type} [Field K] [NumberField K] {d : Scripts K} {c : Frame d I}
variable {A : Obj.{0}} {A' : RankCircuits.NSA.Obj.{0}} {a : Fibres c A A'}
variable {p : HP d.S A} {q : RankCircuits.Pas.HP d.U A'} {M : d.Lo} (t : Picture c M)

theorem eligibleV {s : Subgroup Gate} {u : Subgroup RFS.Gate}
    (h : Jets.Eligible d.n s M) (k : ∀ g ∈ s, d.e g ∈ u) :
    t.Sends (RFS.Jets.Eligible d.r u) :=
  (t.eligible h k).mono fun _ z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2⟩

theorem plainV (r : PortPair c.space a p q) (h : Jets.Plain d.n p M) :
    t.Sends (RFS.Jets.Plain d.r q) :=
  (t.plain r h).mono fun _ z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩

theorem lowV {ε : ℝ} (h : Jets.Low d.n ε M) : t.Sends (RFS.Jets.Low d.r ε) :=
  t.low h

theorem clearsV {s : ℝ} (h : Jets.Clears d.n s M) : t.Sends (RFS.Jets.Clears d.r s) :=
  t.clears s h

omit [NumberField K] in
theorem atV {r : Nat.Primes} {w : FinEmb K r} (h : Jets.At w M) :
    t.Sends (RFS.Jets.At w) :=
  t.atPlace w h

omit [NumberField K] in
theorem onPortV (r : PortPair c.space a p q) (h : Jets.OnPort p M) :
    t.Sends (RFS.Jets.OnPort q) :=
  t.onPort r h
end ArenaTransport.Picture

end

noncomputable section
namespace ArenaTransport.Session
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas Jets
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
variable {I : Type} {u : ParamV} {M : Type} {s : ℝ} {sp : Spectator}
variable {D : RFS.ActDataV u} {l : RFS.LayoutV u M}
variable {c : Frame (scripts sp D l) I} {V : WorkshopV (issued sp D) s}
variable {W : RFS.Jets.WorkshopV D s} (h : Session c V W)
variable {X : (scripts sp D l).Lo} (p : Picture c X)

local instance idxOrder (a : Spectator) : Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx a.S := a.idx
include h

theorem tri (k : TriV V X) : p.Sends (RFS.Jets.TriV W) :=
  p.rows (h.probe.first.le h.probe.first.swap) k

theorem total (k : TotalV V X) : p.Sends (RFS.Jets.TotalV W) :=
  p.rows ((h.fl.first.swap.add h.probe.first).le (h.fl.first.add h.probe.first.swap)) k

theorem overflow (k : OverflowV V X) : p.Sends (RFS.Jets.OverflowV W) :=
  p.rows (((c.size.lengthAt u s none).reading.add h.probe.first).le
    (h.fl.first.add h.probe.first.swap)) k

theorem side (k : SideV V X) : p.Sends (RFS.Jets.SideV W) :=
  ((p.plainV h.port k.plain).both ((h.tri p k.tri).both (p.rows h.fl.diag k.diag))).mono
    fun _ a => ⟨a.1,a.2.1,a.2.2⟩

theorem banded (k : ∀ x y g, Op.coeff X x y g ≠ 0 →
    hval (V.probe x) ≤ hval (V.probe y) + band sp.n s) :
    p.Sends (fun B => ∀ x y g, RFS.Op.coeff B x y g ≠ 0 →
      RankCircuits.NSA.hval (W.probe x) ≤ RankCircuits.NSA.hval (W.probe y) + RFS.Jets.band D.n s) :=
  p.rows (h.probe.first.le (h.probe.first.swap.add (c.size.band s).reading)) k

def mask : Operators c.space (Op.mask (lowRows V.probe (band sp.n s)))
    (RFS.Op.mask (RFS.Jets.Y8 W.probe (RFS.Jets.band D.n s))) :=
  Operators.lowRows h.probe (c.size.band s)

end ArenaTransport.Session

end

noncomputable section
namespace ArenaTransport.Session
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2 NSA Pas Jets
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
variable {I : Type} {u : ParamV} {M : Type} {s : ℝ} {sp : Spectator}
variable {D : RFS.ActDataV u} {l : RFS.LayoutV u M}
variable {c : Frame (scripts sp D l) I} {V : WorkshopV (issued sp D) s}
variable {W : RFS.Jets.WorkshopV D s} (h : Session c V W)
variable {X Y : (scripts sp D l).Lo} (p : Picture c X) (q : Picture c Y)
variable (J : RFS.Jets.ArchKitV D.arena) (S : SwitchV D.arena M)

local instance idxTests (a : Spectator) : Conjectures.Bsd.ShaAvArenaV2.NSA.HIdx a.S := a.idx
include h

def testF (β : M → ℤ) (t : pΓ u) :
    Operators c.space (V.testF J (layout l) β t) (W.testF J l β t) :=
  (Operators.torTest J (c.size.lengthAt u s none) (u.lvl none) t
    (gatesV D.arena (layout l) (u.lvl_dvd _) β)
    (RFS.Jets.gatesV D.arena l (u.lvl_dvd _) β)
    (wire_gates D l (u.lvl_dvd _) β)).inflate (h.station none)

def testO (i : Fin u.cap) (β : M → ℤ) (e : Fin u.dim) :
    Operators c.space (V.testO J (layout l) i β e) (W.testO J l i β e) :=
  (Operators.formalTest J (c.size.lengthAt u s (some i)) (c.size.probe u s)
    (u.lvl (some i)) e
    (gatesV D.arena (layout l) (u.lvl_dvd _) β)
    (RFS.Jets.gatesV D.arena l (u.lvl_dvd _) β)
    (wire_gates D l (u.lvl_dvd _) β)).inflate (h.both (some i))

end ArenaTransport.Session

end

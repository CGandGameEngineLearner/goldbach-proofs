import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC14C15a
import Conjectures.Bsd.ClosureExportRadcomBook2Keep

/-!
Faithful signature-only mirror of C03/SpecArrow/Defs.lean, IsoSat/Defs.lean,
Cat/Diagram/{Basic,Rack,RackAPI}.lean, and C04/Exact/{KD,Defs}.lean
(openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.MegaC14C15

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box SlotV)

namespace Coh

namespace Place

variable {W : Coh} (v : W.Place)

/-- A generic arrow specializes to an arrow on reductions. -/
structure Specializes (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) (g : W.C.Arr) : Prop where
  nonneg : 0 ≤ h
  left : W.Bundle A
  right : W.Bundle B
  on : Arr.On f (W.η.ob A) (W.η.ob B)
  on' : Arr.On g (v.red h A) (v.red h B)
  graph : v.spec h (Ob.plus A B) f.graph = g.graph

def Specializable (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) : Prop :=
  ∃ g, Specializes v h A B f g

open Classical in
/-- Canonical specialization if specializable, zero otherwise. -/
def shadow (h : ℝ) (A B : W.C.Ob) (f : W.G.Arr) : W.C.Arr :=
  if s : ∃ g, Specializes v h A B f g then s.choose
  else (v.red h A).zero (v.red h B)

/-- Arrow specialized on a window. -/
def winShadow (l u : ℝ) (A B : W.C.Ob) (f : W.G.Arr) : W.C.Arr :=
  v.shiftArr u (shadow v (u - l) A B f)

end Place

/-- A generic iso specializing to isos on all indexed places. -/
structure SpecIso (W : Coh) {ι : Sort*} (vs : ι → W.Place)
    (A B : W.C.Ob) (f : W.G.Arr) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  on : Arr.On f (W.η.ob A) (W.η.ob B)
  iso : f.Iso
  specializable (i : ι) {h} : 0 ≤ h → Place.Specializable (vs i) h A B f
  shadow_iso (i : ι) {h} : 0 ≤ h → (Place.shadow (vs i) h A B f).Iso

/-- Small parameter sets for iso saturation. -/
structure IsoSatParams (W : Coh) where
  ga : Set W.G.Arr := ∅
  ca : Set W.C.Arr := ∅
  gc : Set W.G.Cut := ∅
  ga_small : Small.{0} ga
  ca_small : Small.{0} ca
  gc_small : Small.{0} gc

/-- Approximation to the graph of a specializable iso. -/
structure ApproxSpecIso (W : Coh) {α : Type} (vs : α → W.Place)
    (A B : W.C.Ob) (R : ℕ → W.G.Cut) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  rk : W.r A = W.r B
  host : ∀ᶠ n in atTop, W.Host (Ob.plus A B) (R n)
  length : Tendsto (fun n => len (R n)) atTop (𝓝 (W.r A))
  fst : Tendsto (fun n => len ((Ob.fst (W.η.ob A) (W.η.ob B)).map (R n))) atTop (𝓝 (W.r A))
  snd : Tendsto (fun n => len ((Ob.snd (W.η.ob A) (W.η.ob B)).map (R n))) atTop (𝓝 (W.r B))
  red_fst (i : α) {h} : 0 ≤ h →
    Tendsto (fun n => W.charge ((Ob.fst ((vs i).red h A) ((vs i).red h B)).map
      ((vs i).spec h (Ob.plus A B) (R n)))) atTop (𝓝 (W.d ((vs i).red h A)))
  red_snd (i : α) {h} : 0 ≤ h →
    Tendsto (fun n => W.charge ((Ob.snd ((vs i).red h A) ((vs i).red h B)).map
      ((vs i).spec h (Ob.plus A B) (R n)))) atTop (𝓝 (W.d ((vs i).red h B)))

/-- Conclusion of iso saturation. -/
structure IsoSatOut (W : Coh) {α : Type} (vs : α → W.Place) (p : IsoSatParams W)
    {I : Type} (A B : I → W.C.Ob) (R : I → ℕ → W.G.Cut) (e : I → W.G.Arr) : Prop where
  specIso (i : I) : SpecIso W vs (A i) (B i) (e i)
  natural (i j : I) {f g} : f ∈ p.ga → g ∈ p.ga →
    Arr.On f (W.η.ob (A i)) (W.η.ob (A j)) →
    Arr.On g (W.η.ob (B i)) (W.η.ob (B j)) →
    (∀ᶠ n in atTop, (HasPlus.plus f g).map (R i n) ≤ R j n) →
    Arr.comp (e j) f = Arr.comp g (e i)
  shadow_natural (i j : I) (k : α) {h} {f g} : 0 ≤ h → f ∈ p.ca → g ∈ p.ca →
    Arr.On f ((vs k).red h (A i)) ((vs k).red h (A j)) →
    Arr.On g ((vs k).red h (B i)) ((vs k).red h (B j)) →
    (∀ᶠ n in atTop, (HasPlus.plus f g).map ((vs k).spec h (Ob.plus (A i) (B i)) (R i n)) ≤
      (vs k).spec h (Ob.plus (A j) (B j)) (R j n)) →
    Arr.comp (Place.shadow (vs k) h (A j) (B j) (e j)) f =
      Arr.comp g (Place.shadow (vs k) h (A i) (B i) (e i))
  map (i : I) {X Y} : X ∈ p.gc → Y ∈ p.gc →
    W.Host (A i) X → W.Host (B i) Y → len X = len Y →
    (∀ c < len X, ∀ᶠ n in atTop, c ≤ len
      (R i n ⊓ Ob.box (W.η.ob (A i)) (W.η.ob (B i)) X Y)) →
    (e i).map X = Y
  integral (i : I) : W.d (A i) = W.d (B i) →
    (∀ᶠ n in atTop, W.Reg (Ob.plus (A i) (B i)) (R i n)) →
    (∀ c < W.d (A i), ∀ᶠ n in atTop, c ≤ W.deg (Ob.plus (A i) (B i)) (R i n)) →
    W.Integral (A i) (B i) (e i) ∧ (W.lift (A i) (B i) (e i)).Iso

/-- Iso saturation predicate. -/
structure IsoSat (W : Coh) {α : Type} (vs : α → W.Place) : Prop where
  realize (p : IsoSatParams W) {I : Type} (A B : I → W.C.Ob) (R : I → ℕ → W.G.Cut) :
    (∀ i, ApproxSpecIso W vs (A i) (B i) (R i)) → ∃ e, IsoSatOut W vs p A B R e

end Coh

namespace Sheet

variable {C : Sheet} {N : Net}

def tableOf {D : Sheet} (pt : N.V → D.Map C)
    (edge : ∀ e, (pt (N.src e)).Trans (pt (N.tgt e)))
    (X : D.Ob) : C.Table N where
  obj i := (pt i).ob X
  arr e := (edge e).app X

/-- Wide subcategory of quiver diagrams (zero collision with CatDiagramOps). -/
structure Rack [C.Ab] (P : C.Table N → Prop) where
  cat : Sheet
  ab : cat.Ab
  pt : N.V → cat.Map C
  edge (e : N.E) : (pt (N.src e)).Trans (pt (N.tgt e))
  total (i) : (pt i).Total
  pp (i) : (pt i).PP
  add (i) : (pt i).StrictAdd
  sub (i) : (pt i).StrictSub
  quot (i) : (pt i).StrictQuot
  bij : Function.Injective (tableOf pt edge)
  range (T) : (∃ X, tableOf pt edge X = T) ↔ P T
  faithful {f g : cat.Arr} : f.Par g → (∀ i, (pt i).arr f = (pt i).arr g) → f = g
  full {X Y f} : (tableOf pt edge X).IsHom (tableOf pt edge Y) f →
    ∃ g, Arr.On g X Y ∧ ∀ i, (pt i).arr g = f i

namespace Rack

variable [C.Ab] {P : C.Table N → Prop} (R : Rack P)

def table (X : R.cat.Ob) : C.Table N := tableOf R.pt R.edge X

end Rack

end Sheet

namespace Coh

variable (W : Coh) [W.Here] (P : GoodSet)

abbrev RRack := Conjectures.Bsd.MegaC14C15.Sheet.Rack (fun F : W.C.RF => F.IsRF P)

/-- Balanced cut of a restriction family. -/
structure Balanced (F : W.C.RF) (U : SlotV → W.C.Cut) : Prop extends F.IsCut U where
  saturated (i) : W.Saturated (F.obj i) (U i)
  neutral (w) : W.Neutral ((F.T w).sub (U (.tape w)))
  rank : ∃ z, ∀ i, W.r ((F.obj i).sub (U i)) = z * i.scale

/-- Rack for restriction families with multiplier as length. -/
structure RPack where
  rack : RRack W P
  length : rack.cat.Length
  ranked :
    letI := length
    rack.cat.Ranked
  complete :
    letI := length
    rack.cat.Complete
  rho (X : rack.cat.Ob) : (rack.table X).ρ =
    letI := length
    X.rk

/-- Restriction-category regularity (collision-free counterpart to C04Exact.RRegular). -/
class RRegular : Prop extends W.KD P where
  sd {F G : W.C.RF} : F.IsRF P → G.IsRF P → ∀ i,
    W.d (F.obj i) * G.ρ = W.d (G.obj i) * F.ρ
  balanced {F : W.C.RF} {U} : F.IsRF P → Balanced W F U → (F.sub U).IsRF P
  right {F : W.C.RF} {A} : F.IsRF P → W.Neutral A → (F.right A).IsRF P
  pack : Nonempty (RPack W P)

class RTheory : Prop where
  regular (W : Coh) [W.Here] (P : GoodSet) [W.KD P] : RRegular W P

end Coh

end Conjectures.Bsd.MegaC14C15

import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.Stage

/-!
Faithful signature-only mirror of C15/Endpoint/{Geometry,Rectangle,Patch,Desk,Combine}.lean
(openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.MegaC14C15.Endpoint

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.Sheet (Arr Ob)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult

variable {a : ℕ}

def z (i : Fin a) : ℕ := (startPost i).z
def dbl (L : HMat ℕ) : HMat ℕ := L + L

def depth (a : ℕ) : ℕ := 8 * a
def mass (v : Fin a → ℤ) : ℕ := ∑ i, (v i).natAbs ^ 2
def scale (v : Fin a → ℤ) : ℕ := 10 * depth a * mass v

def fr (a : ℕ) : Frame a := Finset.univ.sup fun i : Fin a => (startPost i).fr
def row (v : Fin a → ℤ) : QRow ℕ := ∑ i, (v i : ℚ) • QMat.unitRow (startPost i).z
def S (v : Fin a → ℤ) : HMat ℕ := (depth a : ℚ) • (row v).sq
def yi (m : Fin a → ℕ) (c : Fin a → ℚ) (i : Fin a) : HMat ℕ := (m i : ℚ) • (startPost i).ray (c i)
def Q (m : Fin a → ℕ) (c : Fin a → ℚ) : HMat ℕ := ∑ i, yi m c i

def diagonal (zm : Fin a → ℕ) (m : Fin a → ℕ) : HMat ℕ :=
  ∑ i, (m i : ℚ) • (QMat.unitRow (zm i)).sq

def dec (zm : Fin a → ℕ) (p : Fin a × Coord) : HMat ℕ :=
  p.2.width (zm p.1) 2

def sh (E : Curve) (gs : GaugeSpec E) (zm : Fin a → ℕ) (x : Fin a → Coord → Option KB)
    (p : Fin a × Coord) : LitMult E :=
  p.2.ell E gs (zm p.1) (x p.1 p.2) 2

def Site {E : Curve} (x : Coord → Option KB) (P : E.Point KB) : Prop :=
  ∀ Q : E.Point KB, (∀ d : Coord, d.label Q = x d) → Q = P

def Thick {E : Curve} (zm : Fin a → ℕ) (P : Fin a → E.Point KB) (D : ℕ)
    {R : LR KB} (w : Ec.world E R) : Prop :=
  ∀ i, Ec.zAt E (P i).toProj (Ec.projE E (zm i) w) ^ (4 * D ^ 2) = 0

/-- Rectangle decomposition service (C15/Endpoint/Rectangle.lean). -/
class Rectangle : Prop where
  decompose {a : ℕ} {E : Curve} (gs : GaugeSpec E) {zm m : Fin a → ℕ}
      {x : Fin a → Coord → Option KB} {P : Fin a → E.Point KB} :
    Function.Injective zm → (∀ i, color (zm i) = .E) → (∀ i, 10 < m i) →
    (∀ i, Site (x i) (P i)) →
    ∀ᶠ D in divFilter, ∀ f ∈ (Ec.dLine E D (diagonal zm m)).sects,
      (∀ {R : LR KB} (w : Ec.world E R), Thick zm P D w → f w = 0) →
      ∃ g : Fin a × Coord → (Ec.world E).Fn,
        (∀ p, g p ∈ (Ec.dLine E D (diagonal zm m - dec zm p)).sects) ∧
        f = ∑ p, sh E gs zm x p D * g p

def center (a : ℕ) : HMat ℕ := depth a • HMat.diagId {0}

def Tube (E : Curve) (a D : ℕ) {R : LR KB} (w : Ec.world E R) : Prop :=
  (Ec.projE E 0 w).z ^ (4 * a * D ^ 2) = 0

def rep {T : Tower} [T.CoreBridge] (bm : BaseMultSpec T) (L : HMat ℕ) (x : T.A) : LitMult T.E :=
  bm.baseMult (dbl L) x

def also {ι : Type} {X : Type*} (f : ι → X) (x : X) : Option ι → X
  | none => x
  | some i => f i

/-- Pencil split over an LR patch (C15/Endpoint/Patch.lean). -/
structure Patch (T : Tower) [T.CoreBridge] (gs : GaugeSpec T.E) (bm : BaseMultSpec T)
    (L : HMat ℕ) (Ω : ℕ → {R : LR KB} → Ec.world T.E R → Prop) (C : ℝ) where
  φ : Bool → T.A
  pen : T.Pencil (dbl L) (φ false) (φ true)
  τ : Bool → LitMult T.E
  good (i) : Good gs L (τ i) C
  split : ∀ᶠ D in divFilter, ∃ V ∈ (Ec.dLine T.E D L).sects,
    ∀ i {R : LR KB} (w : Ec.world T.E R), Ω D w →
      rep bm L (φ i) D w = τ i D w * V w

class AxisPatch : Prop where
  axis (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
      (gs : GaugeSpec T.E) (bm : BaseMultSpec T) {a : ℕ} :
    0 < a → ∃ C, Nonempty (Patch T gs bm (center a) (Tube T.E a) C)

def Absorbs (T : Tower) {ι : Type} [Fintype ι]
    (Ω : ℕ → {R : LR KB} → Ec.world T.E R → Prop)
    (A : HMat ℕ) (d : ι → HMat ℕ) (m : ι → LitMult T.E) : Prop :=
  ∀ᶠ D in divFilter, ∀ f ∈ (Ec.dLine T.E D A).sects,
    (∀ {R : LR KB} (w : Ec.world T.E R), Ω D w → f w = 0) →
    ∃ g : ι → (Ec.world T.E).Fn,
      (∀ i, g i ∈ (Ec.dLine T.E D (A - d i)).sects) ∧ f = ∑ i, m i D * g i

/-- Splitting data at a literal target width A (C15/Endpoint/Desk.lean). -/
structure Pair (T : Tower) [T.CoreBridge] (gs : GaugeSpec T.E) (bm : BaseMultSpec T)
    (A L : HMat ℕ) {ι : Type} [Fintype ι] (d : ι → HMat ℕ) (m : ι → LitMult T.E) (C : ℝ) where
  φ : Bool → T.A
  pen : T.Pencil (dbl L) (φ false) (φ true)
  τ : Bool → LitMult T.E
  good (i) : Good gs L (τ i) C
  cover (i) : ImgLE A (dbl L) (rep bm L (φ i)) (also d L) (also m (τ i))
  vanish : ImgLE A (L + dbl L)
    (τ false * rep bm L (φ true) - τ true * rep bm L (φ false)) d m

class Splitting : Prop where
  split (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
      (gs : GaugeSpec T.E) (bm : BaseMultSpec T) {a : ℕ} :
    0 < a →
    ∃ C, ∀ (v : Fin a → ℤ) (m : Fin a → ℕ) (x : Fin a → Coord → Option KB)
      (P : Fin a → T.E.Point KB),
      (∀ i, 10 < m i) → (∀ i, Site (x i) (P i)) → (∑ i, v i • P i) = 0 →
        Nonempty (Pair T gs bm (diagonal z m) (S v) (dec z) (sh T.E gs z x) C)

/-- Quotient of small slope h at mixed width A (C15/Endpoint/Desk.lean). -/
structure Ticket {T : Tower} {W : Coh} (M : Mix T W a)
    (b : Frame a) (A : HMat ℕ) (h : ℝ) where
  ok : b.OK A
  B : W.C.Ob
  bundle : W.Bundle B
  pos : 0 < W.r B
  low : W.d B ≤ h * W.r B
  p : W.C.Arr
  on : Arr.On p (M.obj b A) B
  epi : p.Epi

/-- Support constraint at a literal test multiplier m. -/
structure Ticket.Support {T : Tower} {W : Coh} {M : Mix T W a} {b A h}
    (gs : GaugeSpec T.E) (t : Ticket M b A h) (d : HMat ℕ) (m : LitMult T.E) : Prop where
  fits : b.Fits A d
  adm : Adm gs d m
  kill : (M.mult b A d m).im ≤ (W.η.arr t.p).ker

/-- Energy descent class (C15/Endpoint/Desk.lean). -/
class Descent : Prop where
  bound {a : ℕ} {T : Tower} {W : Coh} [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
      (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
      {M : Mix T W a} [Core M gs hd bm] [Energy M] [Transfer M gs]
      {ι : Type} [Fintype ι] {d : ι → HMat ℕ} {m : ι → LitMult T.E}
      {b : Frame a} {A L : HMat ℕ} {h C : ℝ}
      (t : Ticket M b A h) (k : Pair T gs bm (hmatOnSet (b.mark : Set ℕ) A) L d m C) :
    L.Step → L.Width b.mark → b.Fits A ((4 : ℚ) • L) →
    (∀ i, t.Support gs (d i) (m i)) →
    b.energy (A + L) ≤ h + C

/-- Simultaneous support track on all axes retaining fixed rational sites (Combine.lean). -/
structure Track {T : Tower} {W : Coh} (gs : GaugeSpec T.E) (M : Mix T W a) where
  R : ℝ
  pos : 0 < R
  c : Fin a → ℚ
  big (i) : 200 * (a : ℝ) * R ≤ (c i : ℝ) ^ 2
  x : Fin a → Coord → Option KB
  P : Fin a → T.E.Point ℚ
  site (i) : Site (x i) (Conjectures.Bsd.SeedEcTower.Curve.map T.E (algebraMap ℚ KB) (P i))
  available : ∀ᶠ N : ℕ in atTop, ∃ m : Fin a → ℕ, (∀ i, N ≤ m i) ∧ (∀ i, m i ≤ 2 * N) ∧
    ∃ t : Ticket M (fr a) (Q m c) (∑ i, R * (m i : ℝ)),
      ∀ p, t.Support gs (dec z p) (sh T.E gs z x p)

/-- Rig pairing a ticket with a splitting pair for descent (C15/Endpoint/Descent.lean). -/
structure Rig {T : Tower} {W : Coh} [T.Bridge]
    (gs : GaugeSpec T.E) (bm : BaseMultSpec T)
    {M : Mix T W a} {ι : Type} [Fintype ι] {b : Frame a} {A L : HMat ℕ}
    {d : ι → HMat ℕ} {m : ι → LitMult T.E} {h C : ℝ}
    (t : Ticket M b A h) (k : Pair T gs bm (hmatOnSet (b.mark : Set ℕ) A) L d m C) : Prop where
  step : L.Step
  width : L.Width b.mark
  space : b.Fits A ((4 : ℚ) • L)
  support : ∀ i, t.Support gs (d i) (m i)

end Conjectures.Bsd.MegaC14C15.Endpoint

import Mathlib

/-!
Faithful plain-term signature export for RADCOM Pressure subtree
(Pressure/{Defs,Basic,Cap,CapDefs,CapMap,Clamped,Hard,Host,Objective,Optimizer,
Pens,Pin,PinLimit,Reindex,ScoreCover,Slice,Sliced,SlicedDefs,Strong,Tensor,
TensorEst,TensorRect,TensorReduce,TensorTask}.lean; 24 source files, 3,352 lines).
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp.Pressure

open MeasureTheory

/-- Real-valued length functional on a cut lattice. -/
class Len (L : Type*) where
  len : L → ℝ

export Len (len)

/-- Degree functional with regular domain on a cut lattice. -/
structure Deg (L : Type*) where
  Reg : L → Prop
  deg : L → ℝ

/-- Finite family of nonnegative penalty targets with weights. -/
structure Pens (ι : Type*) (L : Type*) where
  w : ι → ℝ
  tgt : ι → L

namespace Pens

variable {ι κ L M : Type*}

def empty : Pens Empty L := ⟨Empty.elim, Empty.elim⟩
def single (w : ℝ) (x : L) : Pens Unit L := ⟨fun _ => w, fun _ => x⟩
def Nonneg (p : Pens ι L) : Prop := ∀ i, 0 ≤ p.w i
def map (p : Pens ι L) (f : L → M) : Pens ι M := ⟨p.w, f ∘ p.tgt⟩
def scale (p : Pens ι L) (c : ℝ) : Pens ι L := ⟨fun i => c * p.w i, p.tgt⟩
def reindex (p : Pens ι L) (f : κ → ι) : Pens κ L := ⟨p.w ∘ f, p.tgt ∘ f⟩
def append (p : Pens ι L) (q : Pens κ L) : Pens (ι ⊕ κ) L :=
  ⟨Sum.elim p.w q.w, Sum.elim p.tgt q.tgt⟩
def push (p : Pens ι L) (w : ℝ) (x : L) : Pens (ι ⊕ Unit) L := p.append (single w x)
def mass [Fintype ι] (p : Pens ι L) : ℝ := ∑ i, p.w i
def loss [Fintype ι] [Min L] [Len L] (p : Pens ι L) (x : L) : ℝ :=
  ∑ i, p.w i * (len x - len (x ⊓ p.tgt i))

end Pens

namespace Deg

variable {L ι : Type*} (D : Deg L)

/-- Basic submodularity and regularity laws for a degree functional. -/
structure Law [Lattice L] [OrderBot L] [Len L] : Prop where
  reg_bot : D.Reg ⊥
  deg_bot : D.deg ⊥ = 0
  reg_inf {x y : L} : D.Reg x → D.Reg y → D.Reg (x ⊓ y)
  reg_sup {x y : L} : D.Reg x → D.Reg y → D.Reg (x ⊔ y)
  submod {x y : L} : D.Reg x → D.Reg y →
    D.deg (x ⊓ y) + D.deg (x ⊔ y) ≤ D.deg x + D.deg y

/-- Weak upper semicontinuity on the regular domain. -/
structure Weak [Lattice L] [OrderBot L] [Len L] [TopologicalSpace L] : Prop extends D.Law where
  usc : UpperSemicontinuousOn D.deg {x | D.Reg x}
  bdd : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C
  host : ∃ h : L, ∀ ⦃x⦄, D.Reg x → x ≤ h

/-- Restriction of a degree functional to a sub-domain predicate. -/
def restrict (P : L → Prop) : Deg L where
  Reg x := D.Reg x ∧ P x
  deg := D.deg

/-- Legendre-Fenchel upper envelope H(t) = sup_{Reg x} (deg x - t * len x). -/
def H [Len L] (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : L, D.Reg x ∧ r = D.deg x - t * len x}

variable [Min L] [Len L] [Fintype ι]

def penalize (p : Pens ι L) : Deg L where
  Reg := D.Reg
  deg x := D.deg x - p.loss x

def pObj (p : Pens ι L) (t : ℝ) (x : L) : ℝ := D.deg x + t * len x - p.loss x
def P (p : Pens ι L) (t : ℝ) : ℝ := (D.penalize p).H (-t)
def POpt (p : Pens ι L) (t : ℝ) (x : L) : Prop := D.Reg x ∧ D.pObj p t x = D.P p t

def clampedObj (p : Pens ι L) (t : ℝ) (a b : L) (R : ℝ) (x : L) : ℝ :=
  D.pObj ((p.push R a).push R b) (t + R) x - R * len a

def clamped (p : Pens ι L) (t : ℝ) (a b : L) (R : ℝ) : ℝ :=
  D.P ((p.push R a).push R b) (t + R) - R * len a

def pinCost (x : L) (t s : ℝ) : ℝ :=
  t * len x - D.P (Pens.single (t + s) x) t

end Deg

/-- Slope measure package attached to a degree functional. -/
structure Slope where
  μ : Measure ℝ
  isProb : IsProbabilityMeasure μ
  dev : ℝ → ℝ

/-- Minimal abstract coherent host carrying degree, rank, slope, and tensor product. -/
structure PressureHost where
  Ob : Type
  Cut : Type
  [lat : Lattice Cut]
  [bot : OrderBot Cut]
  [lenInst : Len Cut]
  mulOb : Ob → Ob → Ob
  mulCut : Cut → Cut → Cut
  full : Ob → Cut
  D : Ob → Deg Cut
  r : Ob → ℝ
  slope : Ob → Slope
  Bundle : Ob → Prop
  Neutral : Ob → Prop
  Reg : Ob → Cut → Prop
  cap : Ob → Cut → ℝ → ℝ

/-- Tensor pressure formula for penalties on factor `A` inside product `B` with spectator `S`. -/
structure PFormula (W : PressureHost) (S A B : W.Ob) (f : W.Cut → W.Cut)
    {ι : Type*} [Fintype ι] (p : Pens ι W.Cut) : Prop where
  whole (t : ℝ) :
    letI := W.lat; letI := W.lenInst
    (W.D B).P (p.map f) t = ∫ z, (W.D A).P p (t + z) ∂(W.slope S).μ
  neutral (h : W.Neutral S) (t : ℝ) :
    letI := W.lat; letI := W.lenInst
    (W.D B).P (p.map f) t = W.r S * (W.D A).P p t
  le (t u : ℝ) :
    letI := W.lat; letI := W.lenInst
    (W.D B).P (p.map f) (t + u) ≤ W.r S * (W.D A).P p u + W.r A * (W.D S).H (-t)
  dev (t x : ℝ) :
    letI := W.lat; letI := W.lenInst
    |(W.D B).P (p.map f) t - W.r S * (W.D A).P p (t + x)| ≤ W.r A * (W.slope S).dev x
  hard {X : W.Cut} (hx : @LE.le W.Cut W.lat.toLE X (W.full A)) (t : ℝ) :
    letI := W.lat; letI := W.lenInst
    ((W.D B).restrict (fun Y => @LE.le W.Cut W.lat.toLE Y (f X))).P (p.map f) t =
      ∫ z, ((W.D A).restrict (fun Y => @LE.le W.Cut W.lat.toLE Y X)).P p (t + z) ∂(W.slope S).μ
  hard_neutral (h : W.Neutral S) {X : W.Cut} (hx : @LE.le W.Cut W.lat.toLE X (W.full A)) (t : ℝ) :
    letI := W.lat; letI := W.lenInst
    ((W.D B).restrict (fun Y => @LE.le W.Cut W.lat.toLE Y (f X))).P (p.map f) t =
      W.r S * ((W.D A).restrict (fun Y => @LE.le W.Cut W.lat.toLE Y X)).P p t

/-- Cylinder facts following from tensor pressure. -/
structure CylinderFacts (W : PressureHost) (S A B : W.Ob) (f : W.Cut → W.Cut) (X : W.Cut) : Prop where
  pinCost (h : W.Neutral S) {t s : ℝ} (hts : 0 ≤ t + s) :
    letI := W.lat; letI := W.lenInst
    (W.D B).pinCost (f X) t s = W.r S * (W.D A).pinCost X t s
  reg_iff (h : 0 < W.r S) : W.Reg B (f X) ↔ W.Reg A X
  cap (t : ℝ) :
    W.cap B (f X) t = ∫ z, W.cap A X (t + z) ∂(W.slope S).μ
  cap_neutral (h : W.Neutral S) (t : ℝ) :
    W.cap B (f X) t = W.r S * W.cap A X t

/-- Tensor pressure cylinder package for a product presentation. -/
structure PCylinder (W : PressureHost) (S A B : W.Ob) (f : W.Cut → W.Cut) : Prop where
  formula_fin {n : ℕ} {p : Pens (Fin n) W.Cut} (hp : p.Nonneg)
    (hle : ∀ i, @LE.le W.Cut W.lat.toLE (p.tgt i) (W.full A)) :
    PFormula W S A B f p
  facts {X : W.Cut} (hx : @LE.le W.Cut W.lat.toLE X (W.full A)) :
    CylinderFacts W S A B f X

/-- Pin-cost limit laws (Pressure/{Pin,PinLimit,Clamped,Cap,CapMap}.lean). -/
class PinLimitLaws : Prop where
  clamped_tendsto {L : Type*} [Lattice L] [OrderBot L] [Len L] [TopologicalSpace L]
    (D : Deg L) (hD : D.Weak) {n : ℕ} (p : Pens (Fin n) L) (hp : p.Nonneg)
    (t : ℝ) (a b : L) (hab : a ≤ b) :
    Filter.Tendsto (fun R : ℝ => D.clamped p t a b R) Filter.atTop
      (nhds (sSup {r : ℝ | ∃ x : L, D.Reg x ∧ a ≤ x ∧ x ≤ b ∧ r = D.pObj p t x}))
  pinCost_nonneg {L : Type*} [Lattice L] [OrderBot L] [Len L]
    (D : Deg L) (hD : D.Law) (x : L) {t s : ℝ} (hts : 0 ≤ t + s) :
    0 ≤ D.pinCost x t s

/-- Sliced optimizer and score-cover laws (Pressure/{Slice,Sliced,Objective,Optimizer,ScoreCover}.lean). -/
class SlicedOptimizerLaws : Prop where
  exists_opt {L : Type*} [Lattice L] [OrderBot L] [Len L] [TopologicalSpace L]
    (D : Deg L) (hD : D.Weak) {n : ℕ} (p : Pens (Fin n) L) (hp : p.Nonneg) (t : ℝ) :
    ∃ x : L, D.POpt p t x
  score_cover {L : Type*} [Lattice L] [OrderBot L] [Len L]
    (D : Deg L) (hD : D.Law) {n : ℕ} (p : Pens (Fin n) L) (hp : p.Nonneg)
    (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : L, D.Reg x ∧ D.P p t - ε ≤ D.pObj p t x

/-- Main tensor pressure theorem (mirrors OAI Pressure/TensorTask.lean class TensorPressureTheory). -/
class TensorPressureTheory : Prop where
  full_mul (W : PressureHost) {S A : W.Ob} (hS : W.Bundle S) (hA : W.Bundle A) :
    PCylinder W S A (W.mulOb S A) (fun X => W.mulCut (W.full S) X)
  mul_full (W : PressureHost) {A S : W.Ob} (hA : W.Bundle A) (hS : W.Bundle S) :
    PCylinder W S A (W.mulOb A S) (fun X => W.mulCut X (W.full S))

end Conjectures.Bsd.MegaEcMrp.Pressure

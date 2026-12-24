import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC06Faithful

/-!
Core helper vocabulary for RADCOM C08, TensorPressure, and C07.InputThm
built directly over `ClosureExportRadcomC08Spine` and
`ClosureExportRadcomC06Faithful`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
Cat/Tensor/Extra.lean, Cat/Meets.lean, C03/Cyl/Defs.lean,
Pressure/CapDefs.lean, C08/Diagonal/CapAt.lean, C08/Core/KernelDefs.lean,
C08/Core/Tape.lean, C08/Diagonal/Defs.lean, C08/Diagonal/NetDefs.lean,
C08/Section/OptimalDefs.lean, C08/Section/ScalingDefs.lean,
C08/Section/GammaDefs.lean, C08/Profile/PriceDefs.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter Set Topology MeasureTheory
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC08Spine

/-! ## 1. Cross/cyl, capacity, and anchored meets -/

def obCross {C : Sheet} [C.Tensor] [C.Rectangle] (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  U * Y.full ⊔ X.full * V

def cohCell (W : Coh) (A : W.C.Ob) (lo hi : W.G.Cut) : W.C.Ob :=
  A.cell (W.sat A lo) (W.sat A hi)

def cohCyl (W : Coh) (A B : W.C.Ob) : W.G.Cut → W.G.Cut → W.G.Cut :=
  obCross (W.η.ob A) (W.η.ob B)

def degCap {L : Type*} [LE L] [Len L] (D : Deg L ℝ) (x : L) (t : ℝ) : ℝ :=
  (D.restrict (· ≤ x)).H (-t)

def cohCap (W : Coh) (A : W.C.Ob) : W.G.Cut → ℝ → ℝ :=
  degCap (W.D A)

def cohCapAt (W : Coh) (q : ℝ) (A : W.C.Ob) (X : W.G.Cut) (w : ℝ) : ℝ :=
  cohCap W A X (q * w) / q

def meets {α : Type*} {ι : Sort*} [InfSet α] (x : α) (f : ι → α) : α :=
  sInf (insert x (Set.range f))

theorem meets_le_self {α : Type*} {ι : Sort*} [ConditionallyCompleteLattice α] [OrderBot α]
    (x : α) (f : ι → α) : meets x f ≤ x :=
  (isGLB_csInf (Set.insert_nonempty x (Set.range f))).1 (Set.mem_insert x (Set.range f))

theorem le_meets_iff {α : Type*} {ι : Sort*} [ConditionallyCompleteLattice α] [OrderBot α]
    {x y : α} {f : ι → α} : y ≤ meets x f ↔ y ≤ x ∧ ∀ i, y ≤ f i := by
  have hglb := isGLB_csInf (s := insert x (Set.range f)) (Set.insert_nonempty x (Set.range f))
  constructor
  · intro h
    exact ⟨h.trans (hglb.1 (Set.mem_insert x (Set.range f))),
      fun i => h.trans (hglb.1 (Or.inr (Set.mem_range_self i)))⟩
  · rintro ⟨hx, hf⟩
    refine hglb.2 ?_
    rintro z (rfl | ⟨i, rfl⟩)
    · exact hx
    · exact hf i

/-! ## 2. Kernel operations, diagonals, nets, and section primitives -/

namespace KernelExt

variable {W : Coh} {G : QGroup}

def amplify (T : Kernel W G) (A : W.C.Ob) : Kernel W G where
  obj := A * T.obj
  ker P := (W.η.ob A).full * T.ker P
  width := T.width
  ρ := W.r A * T.ρ

def amplifyRight (T : Kernel W G) (A : W.C.Ob) : Kernel W G where
  obj := T.obj * A
  ker P := T.ker P * (W.η.ob A).full
  width := T.width
  ρ := T.ρ * W.r A

def map (T : Kernel W G) (B : W.C.Ob) (f : W.G.Arr) : Kernel W G where
  obj := B
  ker P := f.map (T.ker P)
  width := T.width
  ρ := T.ρ

def tag [W.Strict] (T : Kernel W G) (r : ℝ) : Kernel W G :=
  map T (T.obj.tag r) ((W.η.ob T.obj).enter r)

structure Normal (T : Kernel W G) (R : Rotor W G) : Prop extends T.Input R where
  unit : T.ρ = 1

structure ProfileBox (P : Profile G) where
  left : Profile G
  right : Profile G
  rect : P.Rect left right

def rect (T S : Kernel W G) (F H : Profile G) : W.G.Cut :=
  cohCyl W T.obj S.obj (T.ker F) (S.ker H)

def diag (T S : Kernel W G) (P : Profile G) : W.G.Cut :=
  ⨅ b : ProfileBox P, rect T S b.left b.right

structure Pass (T : Kernel W G) (R : Rotor W G) (A : W.C.Ob) (X U : W.G.Cut) : Prop where
  le : U ≤ (W.η.ob (T.obj * A)).full
  leak (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
      gap U (cohCyl W T.obj A (T.ker P) (R.action.tr A X y)) ≤ T.ρ * P.mass * ε

def gamma (T : Kernel W G) (R : Rotor W G) (A : W.C.Ob) (X : W.G.Cut) : W.G.Cut :=
  have : Nonempty W.G.Cut := ⟨⊥⟩
  Classical.epsilon fun V => ∀ U, U ≤ V ↔ Pass T R A X U

def masked (T : Kernel W G) (R : Rotor W G) (A : W.C.Ob) (X : W.G.Cut) (M : Profile G) : W.G.Cut :=
  gamma T R A X ⊓ T.ker M * (W.η.ob A).full

structure GoodFocus (T : Kernel W G) (F : Profile G) (z : Z G) (M : W.G.Cut) (ε : ℝ) : Prop where
  lsc : F.Lsc
  thin : F.ThinAt z ε
  mass_pos : 0 < F.mass
  mass_le : F.mass ≤ ε
  comass_pos : 0 < F.comass
  comass_le : F.comass ≤ ε * z.R
  comass_close : |F.comass - z.R * F.mass| ≤ ε * z.R * F.mass
  reg : W.Reg T.obj (T.ker F)
  mask : W.Reg T.obj M
  rank : len (M ⊓ T.ker F) = len M - F.mass
  cost : -W.deg T.obj M ≤ ε * z.R * F.mass
  objective : -(ε * z.R * F.mass) ≤
    W.deg T.obj (M ⊓ T.ker F) + F.comass * len (M ⊓ T.ker F)
  dev : (W.slope (cohCell W T.obj (M ⊓ T.ker F) M)).dev (z.R * len M) ≤ ε * z.R * F.mass

end KernelExt

structure KNet (W : Coh) (G : QGroup) (ι : Type*) where
  obj : W.C.Ob
  mask : W.G.Cut
  tape : ι → Kernel W G
  side : ι → W.C.Ob
  arrow : ι → W.G.Arr

namespace KNet

variable {W : Coh} {G : QGroup} {ι : Type*} (N : KNet W G ι)

structure Basic : Prop where
  mask : W.Reg N.obj N.mask
  tape (i : ι) : (N.tape i).Basic
  side (i : ι) : W.Bundle (N.side i)
  arrow (i : ι) : W.Integral N.obj ((N.tape i).obj * N.side i) (N.arrow i)

structure Clear : Prop where
  mask : W.Clear N.obj N.mask
  side (i : ι) : W.Neutral (N.side i)

structure Input (R : Rotor W G) : Prop extends N.Basic where
  input (i : ι) : (N.tape i).Input R

def kernel (P : ι → Profile G) (z : Z G) : W.G.Cut :=
  meets N.mask fun i =>
    (N.arrow i).comap ((N.tape i).ker ((P i).rt z) * (W.η.ob (N.side i)).full)

def diag (T : Kernel W G) (L : W.G.Cut) (P : ι → Profile G) : W.G.Cut :=
  meets (L * N.mask) fun i =>
    ((W.η.ob T.obj).id * N.arrow i).comap
      (KernelExt.diag T (N.tape i) (P i) * (W.η.ob (N.side i)).full)

end KNet

/-! ## 3. Core action scaling & kernel price basic laws -/

namespace CoreActionExt

variable {W : Coh} {G : QGroup} (Φ : CoreAction W G)

def trPens {ι : Type*} (A : W.C.Ob) (p : Pens ι W.G.Cut) (z : Z G) : Pens ι W.G.Cut :=
  (p.map fun X => Φ.tr A X z).scale z.R

class CapScaling : Prop where
  cap_tr {A : W.C.Ob} {X : W.G.Cut} (h : Φ.Core A X) (z : Z G) (t : ℝ) :
    cohCap W A (Φ.tr A X z) (z.R * t) = z.R * cohCap W A X t

class PScaling : Prop extends Φ.Basic, Scaling Φ where
  P_tr {A : W.C.Ob} (h : W.Neutral A)
    {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (z : Z G) (t : ℝ) :
    (W.D A).P (trPens Φ A p z) (z.R * t) = z.R * (W.D A).P p t

end CoreActionExt

class KernelPriceBasic {G : QGroup} (k : KernelPrice G) : Prop where
  nonneg {P : Profile G} (h : P.Lsc) (w : ℝ) : 0 ≤ k.cost w P
  eq_zero {P : Profile G} (h : P.Lsc) {w : ℝ} (hw : w ≤ P.mass) : k.cost w P = 0
  zero (w : ℝ) : k.cost w 0 = 0
  lower {P : Profile G} (h : P.Lsc) (w : ℝ) :
    ↑((w - P.mass) * P.comass : ℝ) ≤ k.cost w P
  rt {P : Profile G} (h : P.Lsc) (w : ℝ) (z : Z G) :
    k.cost w (P.rt z) = ↑z.R * k.cost w P
  ltv {P : Profile G} (h : P.Lsc) (w : ℝ) (z : Z G) :
    k.cost w (P.ltv z) = ↑z.R * k.cost w P
  scale {P : Profile G} (h : P.Lsc) (w : ℝ) {r : ℝ} (hr : 0 < r) :
    k.cost (r * w) (P.scale r) = ↑(r ^ 2 : ℝ) * k.cost w P
  regular {P : Profile G} (h : P.Lsc) {w : ℝ} (hw : P.mass < w)
      (hc : k.cost w P ≠ ⊤) : k.Regular P
  regular_sup {P Q : Profile G} : k.Regular P → k.Regular Q → k.Regular (P ⊔ Q)
  regular_inf {P Q : Profile G} : k.Regular P → k.Regular Q → k.Regular (P ⊓ Q)
  exists_thin (ε : ℝ) (h : 0 < ε) :
    ∃ P : Profile G, k.Regular P ∧ 0 < P.mass ∧ P.ThinAt 1 ε

end Conjectures.Bsd.RadcomMegaC07C08

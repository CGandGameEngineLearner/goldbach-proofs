import Mathlib

/-!
Faithful zero-sugar signature export for HeckeWeil AR foundational layer:
valuative and rank lattices, CAT(0) cones, axial and weak BT spaces,
filtrations, solar maps, cone costs, registers, and arithmetic data.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/AR/{LatticeDefs,GeometryDefs,Flags,Solar,Cost,Register,Arith}
-/

noncomputable section

namespace Conjectures.Bsd.HwCoreMega.AR

open MeasureTheory Filter Set
open scoped unitInterval Topology Classical

/-! ## Lattice Definitions (AR.LatticeDefs) -/

class Len (L : Type*) where
  len : L → ℝ

export Len (len)

class ValLat (L : Type*) extends Lattice L, Len L where
  len_mono : Monotone (len : L → ℝ)
  len_val : ∀ x y : L, len (x ⊓ y) + len (x ⊔ y) = len x + len y

export ValLat (len_mono len_val)

class Strict (L : Type*) [ValLat L] : Prop where
  strictMono_len : StrictMono (len : L → ℝ)

structure Val (L : Type*) [Lattice L] where
  eval : L → ℝ
  mono : Monotone eval
  add : ∀ x y : L, eval (x ⊓ y) + eval (x ⊔ y) = eval x + eval y

def lenVal (L : Type*) [ValLat L] : Val L := ⟨len, len_mono, len_val⟩
def gap {L : Type*} [ValLat L] (x y : L) : ℝ := len x - len (x ⊓ y)
def d1 {L : Type*} [ValLat L] (x y : L) : ℝ := gap x y + gap y x

class RankLat (L : Type*) extends CompleteLattice L, ValLat L, MetricSpace L where
  len_bot : len (⊥ : L) = 0
  dist_eq_d1 : ∀ x y : L, dist x y = d1 x y
  strict : Strict L
  complete : CompleteSpace L

def total (L : Type*) [RankLat L] : ℝ := len (⊤ : L)

class Shift (X : Type*) where
  shift : X → ℝ → X
  rate : ℝ

export Shift (shift rate)

class Axis (X : Type*) extends Len X, Zero X, Shift X where
  rate_nonneg : 0 ≤ rate
  shift_zero : ∀ x : X, shift x 0 = x
  shift_shift : ∀ (x : X) (s t : ℝ), shift (shift x s) t = shift x (s + t)
  len_zero : len (0 : X) = 0
  len_shift : ∀ (x : X) (s : ℝ), len (shift x s) = len x + rate * s

def anchor {X : Type*} [Axis X] (t : ℝ) : X := shift 0 t

class ShiftLat (X : Type*) extends ValLat X, Axis X where
  shift_mono : ∀ s : ℝ, Monotone (fun x : X => shift x s)
  monotone_shift : ∀ x : X, Monotone (shift x)

def Capped {X : Type*} [ShiftLat X] (x : X) : Prop :=
  ∃ a b : ℝ, anchor a ≤ x ∧ x ≤ anchor b

def clip {X : Type*} [ShiftLat X] (x : X) (a b : ℝ) : X :=
  x ⊓ anchor b ⊔ anchor a

def InCap {X : Type*} [ShiftLat X] (a b : ℝ) (x : X) : Prop :=
  anchor a ≤ x ∧ x ≤ anchor b

def call {X : Type*} [ShiftLat X] (x y : X) (s : ℝ) : ℝ :=
  gap y (shift x s)

/-! ## CAT(0) Geometry and Cones (AR.GeometryDefs) -/

/-- Pure-Mathlib CAT(0) geodesic space interface with unit-interval chords. -/
class CATSpace (X : Type*) [MetricSpace X] where
  chord : X → X → I → X
  chord_zero : ∀ x y : X, chord x y 0 = x
  chord_one : ∀ x y : X, chord x y 1 = y
  dist_chord_le : ∀ (x y z : X) (t : I),
    dist z (chord x y t) ^ 2 ≤
      (1 - (t : ℝ)) * dist z x ^ 2 + (t : ℝ) * dist z y ^ 2 -
        (t : ℝ) * (1 - (t : ℝ)) * dist x y ^ 2

export CATSpace (chord)

def size {X : Type*} [Dist X] [Zero X] (x : X) : ℝ := dist x 0

def pair {X : Type*} [Dist X] [Zero X] (x y : X) : ℝ :=
  (size x ^ 2 + size y ^ 2 - dist x y ^ 2) / 2

class Cat (X : Type*) extends MetricSpace X, Zero X where
  comparison : CATSpace X
  complete : CompleteSpace X

def halfChord {X : Type*} [MetricSpace X] [CATSpace X] (x y : X) : X :=
  chord x y ⟨1 / 2, by constructor <;> norm_num⟩

class Dil (X : Type*) where
  dil : ℝ → X → X

export Dil (dil)

class Cone (X : Type*) extends Cat X, Dil X where
  dil_nonpos : ∀ {t : ℝ}, t ≤ 0 → ∀ x : X, dil t x = 0
  dil_one : ∀ x : X, dil 1 x = x
  dil_mul : ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s → ∀ x : X, dil (t * s) x = dil t (dil s x)
  dist_dil : ∀ {t : ℝ}, 0 ≤ t → ∀ x y : X, dist (dil t x) (dil t y) = t * dist x y
  dist_dil_self : ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s → ∀ x : X,
    dist (dil t x) (dil s x) = |t - s| * size x

def cadd {X : Type*} [Cone X] (x y : X) : X :=
  letI : CATSpace X := Cat.comparison
  dil 2 (halfChord x y)

class Axial (X : Type*) extends Cat X, Axis X where
  dist_sq_shift : ∀ (x y : X) (s : ℝ),
    dist (shift x s) y ^ 2 = dist x y ^ 2 + 2 * s * (len x - len y) + rate * s ^ 2

class AxialCone (X : Type*) extends Cone X, Axial X

class WBT (X : Type*) extends Axial X, ShiftLat X where
  dist_sq_sort : ∀ x y z w : X,
    dist (x ⊓ y) (z ⊓ w) ^ 2 + dist (x ⊔ y) (z ⊔ w) ^ 2 ≤
      dist x z ^ 2 + dist y w ^ 2

def tightSet (X : Type*) [WBT X] : Set X := closure {x | Capped x}
def Tight {X : Type*} [WBT X] (x : X) : Prop := x ∈ tightSet X

class BT (X : Type*) extends WBT X where
  tight : ∀ x : X, Tight x

class WBTCone (X : Type*) extends WBT X, AxialCone X where
  dil_mono : ∀ t : ℝ, Monotone (dil t : X → X)

class BTCone (X : Type*) extends BT X, WBTCone X

/-! ## Filtrations (AR.Flags) -/

def tailLen {L : Type*} [RankLat L] (f : ℝ → L) (t : ℝ) : ℝ :=
  len (f t) - if t ≤ 0 then total L else 0

structure IsFil {L : Type*} [RankLat L] (f : ℝ → L) : Prop where
  anti : Antitone f
  left : ∀ t : ℝ, ContinuousWithinAt f (Iic t) t
  tail : Integrable (fun t => (1 + |t|) * tailLen f t) volume

universe u v

class Flags (X : Type u) extends BTCone X where
  Obj : Type u
  rankLat : RankLat Obj
  cut : X → ℝ → Obj
  ind : Obj → X
  isFil_cut : ∀ x : X, IsFil (cut x)
  exists_cut : ∀ f : ℝ → Obj, IsFil f → ∃ x : X, cut x = f
  le_iff_cut : ∀ {x y : X}, x ≤ y ↔ ∀ t : ℝ, cut x t ≤ cut y t
  len_eq_cut : ∀ x : X, len x = ∫ t, tailLen (cut x) t
  cut_zero : ∀ t : ℝ, cut (0 : X) t = if t ≤ 0 then ⊤ else ⊥
  cut_shift : ∀ (x : X) (s t : ℝ), cut (shift x s) t = cut x (t - s)
  cut_dil : ∀ {s : ℝ}, 0 < s → ∀ (x : X) (t : ℝ), cut (dil s x) t = cut x (t / s)
  cut_ind : ∀ (U : Obj) (t : ℝ),
    cut (ind U) t = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥

def Obj (X : Type u) [Flags X] : Type u := Flags.Obj X
def cut {X : Type u} [Flags X] : X → ℝ → Obj X := Flags.cut
def ind {X : Type u} [Flags X] : Obj X → X := Flags.ind

/-! ## Solar Maps and Charges (AR.Solar) -/

def IsRay {X : Type*} [MetricSpace X] (p : ℝ → X) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → dist (p s) (p t) = |s - t| * dist (p 0) (p 1)

def rayPair {X : Type*} [Cat X] (p : ℝ → X) (z : X) : ℝ :=
  limUnder atTop (fun t : ℝ => (size (p t) ^ 2 - dist (p t) z ^ 2) / (2 * t))

structure Tits (X : Type*) [Cat X] where
  path : ℝ → X
  isRay : IsRay path
  nonpos : ∀ ⦃s : ℝ⦄, s ≤ 0 → path s = 0

structure IsSolar {X Y : Type*} [Cone X] [Cat Y] (R : X → Y) : Prop where
  size : ∀ x : X, AR.size (R x) = AR.size x
  dist_le : ∀ x y : X, dist (R x) (R y) ≤ dist x y

structure AxialSolar {X Y : Type*} [AxialCone X] [Axial Y] (R : X → Y) : Prop
    extends IsSolar R where
  shift : ∀ (x : X) (t : ℝ), R (AR.shift x t) = AR.shift (R x) t

structure OrderedSolar {X Y : Type*} [BTCone X] [WBT Y] (R : X → Y) : Prop
    extends AxialSolar R where
  mono : Monotone R

def charge {X Y : Type*} [Cone X] [Cat Y] (R : X → Y) (x : X) : Y → ℝ :=
  rayPair (fun t => R (dil t x))

/-! ## Cone Costs, Registers, and Arithmetic (AR.Cost, Register, Arith) -/

def GeoConvex {X : Type*} [Cat X] (g : X → WithTop ℝ) : Prop :=
  letI : CATSpace X := Cat.comparison
  ∀ (x y : X) (t : I), g (chord x y t) ≤
    ((1 - (t : ℝ) : ℝ) : WithTop ℝ) * g x + ((t : ℝ) : WithTop ℝ) * g y

def ConeHomog {X : Type*} [Cone X] (g : X → WithTop ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : X, g (dil t x) = (t : WithTop ℝ) * g x

def Submod {X : Type*} [Lattice X] (g : X → WithTop ℝ) : Prop :=
  ∀ x y : X, g (x ⊓ y) + g (x ⊔ y) ≤ g x + g y

structure ConeCost {X : Type*} [Cone X] (g : X → WithTop ℝ) : Prop where
  convex : GeoConvex g
  lsc : LowerSemicontinuous g
  homog : ConeHomog g

structure BTCost {X : Type*} [BTCone X] (g : X → WithTop ℝ) : Prop extends ConeCost g where
  submod : Submod g
  shift : ∃ a : ℝ, ∀ (x : X) (t : ℝ), g (AR.shift x t) = g x + ((t * a : ℝ) : WithTop ℝ)

def objective {X : Type*} [Cat X] (g : X → WithTop ℝ) (x : X) : WithTop ℝ :=
  g x + ((size x ^ 2 / 2 : ℝ) : WithTop ℝ)

def IsHN {X : Type*} [Cat X] (g : X → WithTop ℝ) (p : X) : Prop :=
  ∀ x : X, objective g p ≤ objective g x

def hn {X : Type*} [Cat X] (g : X → WithTop ℝ) : X :=
  if h : ∃ p : X, IsHN g p then h.choose else 0

def reward {ι : Type*} (ν : ι → ℝ) {X : Type*} [Cone X] {Y : ι → Type*} [∀ i, Cat (Y i)]
    (R : ∀ i, X → Y i) (s : Finset ι) (z : ∀ i, Y i) (f x : X) : ℝ :=
  pair x f + ∑ i ∈ s, ν i * charge (R i) x (z i)

def aug {ι : Type*} (ν : ι → ℝ) {X : Type*} [Cone X] {Y : ι → Type*} [∀ i, Cat (Y i)]
    (R : ∀ i, X → Y i) (h : X → WithTop ℝ) (s : Finset ι) (z : ∀ i, Y i) (f x : X) : WithTop ℝ :=
  h x + ((-reward ν R s z f x : ℝ) : WithTop ℝ)

structure GoodHeight {ι : Type*} (ν : ι → ℝ)
    {X : Type*} [AxialCone X] {Y : ι → Type*} [∀ i, Axial (Y i)]
    (R : ∀ i, X → Y i) (h : X → WithTop ℝ) : Prop where
  weights : ∀ i, 0 ≤ ν i
  solar : ∀ i, AxialSolar (R i)
  nonneg : ∀ x, 0 ≤ h x
  anchor : ∀ t, h (AR.anchor t) = 0
  homog : ConeHomog h
  lsc : LowerSemicontinuous h
  aug_convex : ∀ s z, GeoConvex (aug ν R h s z 0)

structure Arithmetic {ι : Type*} (ν : ι → ℝ)
    {X : Type*} [BTCone X] {Y : ι → Type*} [∀ i, WBT (Y i)]
    (R : ∀ i, X → Y i) (h : X → WithTop ℝ) : Prop extends GoodHeight ν R h where
  mono : ∀ i, Monotone (R i)
  aug_submod : ∀ s z, Submod (aug ν R h s z 0)

class WindowLat (X : Type*) extends ConditionallyCompleteLattice X, ShiftLat X where
  strict : Strict X
  capped : ∀ x : X, Capped x

structure IsSpec {L X : Type*} [RankLat L] [ShiftLat X] (S : L → ℝ → X) : Prop where
  rate : Shift.rate (X := X) = total L
  nonpos : ∀ (x : L) {t : ℝ}, t ≤ 0 → S x t = 0
  mono : ∀ {x y : L}, x ≤ y → ∀ t : ℝ, S x t ≤ S y t
  bot : ∀ t : ℝ, S ⊥ t = 0
  top : ∀ {t : ℝ}, 0 ≤ t → S ⊤ t = anchor t
  len : ∀ (x : L) {t : ℝ}, 0 ≤ t → AR.len (S x t) = t * AR.len x
  inf_anchor : ∀ (x : L) {s t : ℝ}, 0 ≤ s → s ≤ t → S x t ⊓ anchor s = S x s
  sup_anchor : ∀ (x : L) {s t : ℝ}, 0 ≤ s → s ≤ t → S x t ⊔ anchor s = shift (S x (t - s)) s

def defect {L X : Type*} [RankLat L] [ShiftLat X] (S : L → ℝ → X) (x y : L) (t : ℝ) : ℝ :=
  len (S x t ⊓ S y t) - t * len (x ⊓ y)

structure Register {ι : Type v} (ν : ι → ℝ) where
  L : Type u
  rankLat : RankLat L
  X : ι → Type u
  windowLat : ∀ i, WindowLat (X i)
  ht : L → WithTop ℝ
  ht_nonneg : ∀ x : L, 0 ≤ ht x
  ht_bot : ht ⊥ = 0
  ht_top : ht ⊤ = 0
  spec : (i : ι) → L → ℝ → X i
  isSpec : ∀ i, IsSpec (spec i)
  angle : ∀ (x y : L) (s : Finset ι) (t : ι → ℝ),
    (∀ i ∈ s, 0 ≤ t i) →
    ht (x ⊓ y) + ht (x ⊔ y) +
      ((∑ i ∈ s, ν i * defect (spec i) x y (t i) : ℝ) : WithTop ℝ) ≤
      ht x + ht y

def specialize {X : Type*} [Flags X] {Y : Type*} (R : X → Y) (U : Obj X) (t : ℝ) : Y :=
  R (dil t (ind U))

structure Arith {ι : Type v} (ν : ι → ℝ) where
  X : Type u
  Y : ι → Type u
  flags : Flags X
  localBT : ∀ i, WBT (Y i)
  R : ∀ i, X → Y i
  h : X → WithTop ℝ
  arith : Arithmetic ν R h

def Arith.L {ι : Type v} {ν : ι → ℝ} (a : Arith.{u, v} ν) : Type u :=
  letI := a.flags
  Obj a.X

def Arith.ht {ι : Type v} {ν : ι → ℝ} (a : Arith.{u, v} ν) (U : a.L) : WithTop ℝ :=
  letI := a.flags
  a.h (ind U)

def Arith.spec {ι : Type v} {ν : ι → ℝ} (a : Arith.{u, v} ν) (i : ι) (U : a.L) (t : ℝ) : a.Y i :=
  letI := a.flags
  specialize (a.R i) U t

end Conjectures.Bsd.HwCoreMega.AR

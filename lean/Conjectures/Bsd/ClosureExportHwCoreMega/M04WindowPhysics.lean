import Mathlib

/-!
Faithful zero-sugar signature export for HeckeWeil Window geometry,
piecewise-linear cones, folding charts, ray bundles, and strip density.
Disjoint from Window.Profile and Window.Rear slices in ErZeroMacro.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/Window/{Angle,Cone,ConePL,Density,Direction,
  DirectionLemmas,Folding,FoldMap,PlaneStrip,RayBundle,Weight}
-/

noncomputable section

namespace Conjectures.Bsd.HwCoreMega.WinPhys

open MeasureTheory Real Set

abbrev Plane := Fin 2 → ℝ

def unitCell : Set ℝ := Set.Icc 0 1

def density (x : ℝ) : ℝ := 2 / (Real.pi * (1 + x ^ 2) ^ 2)

def ray (r x : ℝ) : Plane := ![r * x, r]

structure Cell where
  a : ℝ
  b : ℝ
  slope : b ≠ 0

def Cell.coord (c : Cell) (y : ℝ) : ℝ := c.a + c.b * y

def Cell.interval (c : Cell) : Set ℝ := c.coord '' Set.Ioo 0 1

def Cell.lift (c : Cell) (r y : ℝ) : Plane := ray r (c.coord y)

def Cell.jac (c : Cell) (y : ℝ) : ℝ := |c.b| * density (c.coord y)

def Cell.tangent (c : Cell) : Plane →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z 0 - c.a * z 1) / c.b
    map_add' := fun x y => by simp only [Pi.add_apply]; ring
    map_smul' := fun t x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  }

def seg (z : Plane) : ℝ := |z 0| + |z 1|

def IsHP (f : Plane → ℝ) : Prop :=
  (∀ x y : Plane, f (x + y) ≤ f x + f y) ∧
  (∀ (t : ℝ) (x : Plane), 0 ≤ t → f (t • x) = t * f x)

/-- Folded piecewise-linear cell cover on the momentum plane (Window.Folding). -/
structure Fold where
  D : Plane → ℝ
  Y : Plane → ℝ
  regularD : IsHP D
  regularY : IsHP Y
  nonnegY : ∀ z, 0 ≤ Y z
  upperY : ∀ z, Y z ≤ seg z
  K : ℝ
  K_nonneg : 0 ≤ K
  defect : ∀ x y : Plane, |Y (x + y) - Y x - Y y| ≤ K * (D x + D y - D (x + y))
  n : ℕ
  chart : Fin n → Cell
  disjoint : Pairwise fun i j => Disjoint (chart i).interval (chart j).interval
  d : Fin n → (Plane →L[ℝ] ℝ)
  different : Function.Injective d
  le : ∀ i z, d i z ≤ D z
  hits : ∀ i {r y : ℝ}, 0 ≤ r → y ∈ unitCell → D ((chart i).lift r y) = d i ((chart i).lift r y)
  lifts : ∀ i {r y : ℝ}, 0 ≤ r → y ∈ unitCell → Y ((chart i).lift r y) = r * y
  mass : Fin n → ℝ
  mass_nonneg : ∀ i, 0 ≤ mass i
  mass_le : ∀ i y, y ∈ unitCell → mass i ≤ (chart i).jac y

/-- Normalized planar Cauchy density (Window.Density). -/
def rho (z : Plane) : ℝ := 1 / (2 * Real.pi * (1 + z 0 ^ 2 + z 1 ^ 2) ^ (3 / 2 : ℝ))

/-- Folded cell cover existence with total mass arbitrarily close to 1. -/
def FoldCoverProp : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ F : Fold,
      0 < F.n ∧
      (∀ i : Fin F.n, 0 < (F.chart i).b) ∧
      1 - ε ≤ ∑ i : Fin F.n, F.mass i ∧
      (∀ z : Plane, z 1 = 0 → F.Y z ≤ |z 0|)

/-- Normalization of the ray-bundle plane density (Window.Density / PlaneStrip). -/
def DensityStripProp : Prop :=
  Integrable rho (volume : Measure Plane) ∧
    (∫ z : Plane, rho z ∂(volume : Measure Plane)) = 1

end Conjectures.Bsd.HwCoreMega.WinPhys

import New.Derivatives.Field.HalfIdeal
import New.Derivatives.Vacuum.CubicalFibreEvaluation

/-!
# Signed charts and torsion charts on the intrinsic host from the physical half-ideal

`ERH.VacuumDescent.CubicalFibreModel.SignedCharts` and `TorsionCharts` state their period
conditions on the dictionary lattice `idealLattice E Unit`. On the intrinsic host `E = P.E s` that
lattice is the half-ideal `I⁻¹`, `I = P.halfIdealDenom s`
(`New.Parameters.mem_idealLattice_iff_forall_mem_halfIdeal`), the period lattice of the physical
variety `ℂ^Φ / Φ(I⁻¹)`. `SignedCharts.ofHalfIdeal` and `TorsionCharts.ofHalfIdeal` build the charts
from data whose period conditions are stated on that fractional ideal.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space

open scoped nonZeroDivisors

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : New.Parameters k} {s : ℕ}
variable {K : Type} [Field K] {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

/-- Membership of a one-coordinate vector in the dictionary lattice of the intrinsic host, read on
the physical half-ideal: `l ∈ idealLattice E_s Unit` if and only if `l () ∈ I⁻¹`,
`I = P.halfIdealDenom s`. -/
theorem mem_idealLattice_unit_iff_mem_halfIdeal (l : Unit → P.E s) :
    l ∈ idealLattice (P.E s) Unit ↔
      l () ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ :=
  (New.Parameters.mem_idealLattice_iff_forall_mem_halfIdeal l).trans
    ⟨fun h ↦ h (), fun h _ ↦ h⟩

/-- Signed charts on the intrinsic host `E_s` whose period and automorphy conditions are stated on
the physical half-ideal: the uniformising map kills, and the analytic bases are automorphic for,
the vectors `l` with `l () ∈ I⁻¹`, `I = P.halfIdealDenom s`, the period lattice of
`ℂ^Φ / Φ(I⁻¹)`. The dictionary lattice `idealLattice E_s Unit` is exactly that fractional ideal, so
these are the two lattice fields of `SignedCharts`. -/
def SignedCharts.ofHalfIdeal
    (expMap : (InfinitePlace (P.E s) × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ M.group))
    (holomorphic : ∀ z, HolomorphicAt (fun w ↦ (expMap w).left) z)
    (period : ∀ l : Unit → P.E s,
      l () ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ →
        expMap (realImage l) = 0)
    (basis : (InfinitePlace (P.E s) × Unit → ℂ) → M.chart → ℂ)
    (nonzero : ∀ z i, LandsIn (expMap z).left (M.line.opens i) → basis z i ≠ 0)
    (analytic : ∀ z i, LandsIn (expMap z).left (M.line.opens i) → AnalyticAt ℂ (basis · i) z)
    (transition : ∀ z i j, LandsIn (expMap z).left (M.line.opens i) →
      LandsIn (expMap z).left (M.line.opens j) →
      basis z i * M.line.transition i j _ (expMap z).left = basis z j)
    (automorphy : ∀ l : Unit → P.E s,
      l () ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ →
        ∀ z i, LandsIn (expMap z).left (M.line.opens i) →
          basis (z + realImage l) i = ahMultiplier l z * basis z i)
    (rigidified : ∀ j, LandsIn (complexBase σ) ((M.line.pull M.origin).opens j) →
      basis 0 j * M.rigidification j _ (complexBase σ) = 1) :
    SignedCharts σ M (P.E s) where
  expMap := expMap
  holomorphic := holomorphic
  period l hl := period l ((mem_idealLattice_unit_iff_mem_halfIdeal l).1 hl)
  basis := basis
  nonzero := nonzero
  analytic := analytic
  transition := transition
  automorphy l hl := automorphy l ((mem_idealLattice_unit_iff_mem_halfIdeal l).1 hl)
  rigidified := rigidified

/-- The uniformising map of signed charts on the intrinsic host kills the physical half-ideal: a
vector `l` with `l () ∈ I⁻¹`, `I = P.halfIdealDenom s`, is a period. -/
theorem SignedCharts.expMap_eq_zero_of_mem_halfIdeal (C : SignedCharts σ M (P.E s))
    {l : Unit → P.E s}
    (hl : l () ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹) :
    C.expMap (realImage l) = 0 :=
  C.period l ((mem_idealLattice_unit_iff_mem_halfIdeal l).2 hl)

/-- Torsion charts on the intrinsic host `E_s` whose period conditions are stated on the physical
half-ideal: the points `point l` and the bases `basis l` are required to be periodic for the
vectors `l` with `l () ∈ I⁻¹`, `I = P.halfIdealDenom s`. -/
def TorsionCharts.ofHalfIdeal {F : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ}
    {S : M.chart → PointFn M.X}
    (point : (Unit → P.E s) → (Spec (CommRingCat.of ℂ) ⟶ M.X))
    (period_point : ∀ l : Unit → P.E s,
      l () ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ →
        point l = complexBase σ ≫ M.origin)
    (multiple_point : ∀ N γ, point γ ≫ M.multiple N = point ((N : P.E s) • γ))
    (basis : (Unit → P.E s) → M.chart → ℂ)
    (nonzero : ∀ γ i, LandsIn (point γ) (M.line.opens i) → basis γ i ≠ 0)
    (section_eq : ∀ γ i, LandsIn (point γ) (M.line.opens i) →
      F (realImage γ) = basis γ i * S i _ (point γ))
    (period_basis : ∀ l : Unit → P.E s,
      l () ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ → ∀ j,
        LandsIn (complexBase σ) ((M.line.pull M.origin).opens j) →
        basis l j = ahMultiplier l 0 * basis 0 j)
    (rigidified_basis : ∀ j, LandsIn (complexBase σ) ((M.line.pull M.origin).opens j) →
      basis 0 j * M.rigidification j _ (complexBase σ) = 1)
    (power_basis : ∀ N : ℕ, ∃ c : ℂ, ∀ γ i j, LandsIn (point γ) (M.line.opens i) →
      LandsIn (point ((N : P.E s) • γ)) (M.line.opens j) →
      basis γ i ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (point γ) =
        c * basis ((N : P.E s) • γ) j) :
    TorsionCharts σ M F S where
  point := point
  period_point l hl := period_point l ((mem_idealLattice_unit_iff_mem_halfIdeal l).1 hl)
  multiple_point := multiple_point
  basis := basis
  nonzero := nonzero
  section_eq := section_eq
  period_basis l hl := period_basis l ((mem_idealLattice_unit_iff_mem_halfIdeal l).1 hl)
  rigidified_basis := rigidified_basis
  power_basis := power_basis

/-- The period condition of torsion charts on the intrinsic host, read on the physical
half-ideal: a vector `l` with `l () ∈ I⁻¹`, `I = P.halfIdealDenom s`, is a period of the points. -/
theorem TorsionCharts.period_point_of_mem_halfIdeal
    {F : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ} {S : M.chart → PointFn M.X}
    (D : TorsionCharts σ M F S) {l : Unit → P.E s}
    (hl : l () ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹) :
    D.point l = complexBase σ ≫ M.origin :=
  D.period_point l ((mem_idealLattice_unit_iff_mem_halfIdeal l).2 hl)

end ERH.VacuumDescent.CubicalFibreModel

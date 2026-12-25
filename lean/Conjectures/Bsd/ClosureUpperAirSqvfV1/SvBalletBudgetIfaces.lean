import Mathlib
import Conjectures.Bsd.ClosurePatchUpperBalletAirV4
import Conjectures.Bsd.ClosureDotPort02.AssemblyRecipe

/-!
Pure signature-only interfaces for `Torque/Ballet/{Run,Budget}` and `Torque/Sticky/Finish`
reusing verbatim `BalletV4.{RecipeV4,StripV4,deltaV4,premiumV4,lossV4,roomV4,budgetV4,phiV4}`
from `Conjectures.Bsd.ClosurePatchUpperBalletAirV4`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirSqVfV1.Ballet

open Filter Real
open scoped Topology
open Conjectures.Bsd.PatchUpperBalletAirV4.BalletV4

/-- Literal radius within a ballet round (OAI Torque/Ballet/Budget.lean). -/
def radius (d : RecipeV4) (q : StripV4) (x : ℝ) : ℝ :=
  deltaV4 q d * (q.C + 5 * x)

/-- Rate for gate duration (OAI Torque/Ballet/Budget.lean). -/
def rate (d : RecipeV4) (q : StripV4) (m K : ℝ) : ℝ :=
  K * premiumV4 q d + 16 * m * (100 * roomV4 d q K)

/-- Price allowance for a session within a round (OAI Torque/Ballet/Budget.lean). -/
def toll (d : RecipeV4) (q : StripV4) (m K x : ℝ) : ℝ :=
  2 * deltaV4 q d * (q.C + x) * rate d q m K

/-- Price allowance for an entire round (OAI Torque/Ballet/Budget.lean). -/
def bill (d : RecipeV4) (q : StripV4) (m K : ℝ) : ℝ :=
  2 * toll d q m K q.C + (m / 2) * (41 * roomV4 d q K * (K * deltaV4 q d))

/-- Total loss-multiplier factor (OAI Torque/Ballet/Budget.lean). -/
def factor (m K : ℝ) : ℝ :=
  8 * K + 12800 * m * K + (41 / 2) * m * K ^ 2

/-- Sticky distance interface satisfying sorting, symmetry, and nonnegativity
(OAI Torque/Sticky/Finish.lean). -/
structure SortingDist (P : Type*) [Lattice P] where
  D : P → P → ℝ
  nonneg : ∀ x y : P, 0 ≤ D x y
  sort_eq : ∀ x y : P, D (x ⊓ y) (x ⊔ y) = D x y
  nested : ∀ x y z : P, x ≤ y → y ≤ z → D x y + D y z ≤ D x z

/-- Public task 1 (OAI Torque/Ballet/{Run,Budget}.lean): room bounds, monotonicity,
final radius bound, factor ≥ 1, and `total_bill` over merged `BalletV4`. -/
def SvBalletRoomBills : Prop :=
  (∀ (d : RecipeV4) (q : StripV4) (K : ℝ), 1 ≤ K →
    0 < roomV4 d q K ∧
    K * deltaV4 q d ≤ roomV4 d q K ∧
    deltaV4 q d * q.C ≤ roomV4 d q K ∧
    (d.N : ℝ) * q.tail * (K * deltaV4 q d) ≤ roomV4 d q K) ∧
  (∀ (d : RecipeV4) (q : StripV4),
    Monotone (radius d q) ∧
    radius d q q.C ≤ 8 * (1 + q.C) * deltaV4 q d) ∧
  (∀ (d : RecipeV4) (q : StripV4) (m K : ℝ), 0 < m → 1 ≤ K →
    0 < rate d q m K ∧ Monotone (toll d q m K) ∧ 1 ≤ factor m K) ∧
  (∀ (d : RecipeV4) (q : StripV4) (m K : ℝ), 0 < m → 1 ≤ K →
    (d.N : ℝ) * (1 + q.C) * (deltaV4 q d * premiumV4 q d +
      deltaV4 q d ^ 2 * (1 + q.C + (d.N : ℝ) * q.tail)) ≤ lossV4 q d →
    (d.N : ℝ) * bill d q m K ≤ factor m K * lossV4 q d)

/-- Public task 2 (OAI Torque/Ballet/{Seams,Run}.lean): exact `budgetV4`/`phiV4`/`noV4`
accounting bounds and non-negativity/additivity over `RegV4 d`. -/
def SvBalletRunSpecs : Prop :=
  (∀ (d : RecipeV4) (q : StripV4),
    (∀ r : RegV4 d, 0 < budgetV4 q r) ∧
    (budgetV4 (d := d) q (.none) = (d.N : ℝ) * (8 * (1 + q.C) * deltaV4 q d)) ∧
    (∀ j : RunIdxV4 d, budgetV4 q (.some j) = 8 * (1 + q.C) * deltaV4 q d) ∧
    (∑ r : RegV4 d, budgetV4 q r) = 2 * (d.N : ℝ) * (8 * (1 + q.C) * deltaV4 q d)) ∧
  (∀ (d : RecipeV4) (k : ℕ),
    0 ≤ phiV4 d k ∧ (d.rank = false → phiV4 d k = 0) ∧ (d.rank = true → phiV4 d k = (k : ℝ))) ∧
  (∀ (d : RecipeV4) (q : StripV4) (K : ℝ), 1 ≤ K →
    (∀ j : RunIdxV4 d, (d.N : ℝ) * budgetV4 q (.some j) = budgetV4 (d := d) q (.none)) ∧
    roomV4 d q K = K * deltaV4 q d * (1 + q.C + (d.N : ℝ) * q.tail))

/-- Public task 3 (OAI Torque/Sticky/Finish.lean): compact quadratic-weight mesh
existence, lattice sorting nesting/interval bounds, and supremum continuation step. -/
def SvStickyMeshInterval : Prop :=
  (∀ (r K : ℝ), 0 < r → 0 < K →
    ∃ V : Finset ℝ, V.Nonempty ∧ ∀ w : ℝ, ∃ v ∈ V, K * |w - v| ≤ r * (1 + w ^ 2)) ∧
  (∀ {P : Type*} [Lattice P] (S : SortingDist P) (l u x y : P),
    l ≤ x → x ≤ u → l ≤ y → y ≤ u →
    S.D x y ≤ S.D l u) ∧
  (∀ (c : ℝ) (A : Set ℝ), 0 < c → 0 ∈ A → (∀ t ∈ A, t ≤ c) →
    (∀ t ∈ A, t < c → ∃ h > 0, t + h ≤ c ∧ t + h ∈ A) →
    sSup A = c)

end Conjectures.Bsd.UpperAirSqVfV1.Ballet

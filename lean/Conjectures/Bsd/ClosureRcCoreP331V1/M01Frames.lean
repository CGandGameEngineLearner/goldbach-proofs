import Mathlib

/-!
Pure signature-only analytic and geometric core for
OAI.NumberTheory.RankCircuits.Frames (shared by Sha, Upper, Lower).

Covers: SPD base type, lattice primitive vectors, squared minimum,
dual frame, thickness, eligible set, Separated, fundamental region IsRegion,
unit cube, linear box, determinant band, invariant volume vol, and
the Frames sweet-spot proposition FramesRegionAndPackingProp.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero axioms, zero placeholders, zero forbidden tokens.
-/

noncomputable section

namespace Conjectures.Bsd.RcCoreP331V1.Frames

open Matrix MeasureTheory Topology

/-- Symmetric positive definite real matrix indexed by n. -/
structure SPD (n : Type*) where
  mat : Matrix n n ℝ
  posDef : mat.PosDef

/-- Real quadratic form associated to an SPD matrix. -/
def SPD.eval {n : Type*} [Fintype n] (p : SPD n) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ p.mat *ᵥ x

/-- Cast an integral vector into real coordinates. -/
def zv {n : Type*} (z : n → ℤ) : n → ℝ := fun i => (z i : ℝ)

/-- Embed GL(n, Z) into GL(n, R). -/
def zg {n : Type*} [Fintype n] [DecidableEq n] (γ : GL n ℤ) : GL n ℝ :=
  Units.map ((Int.castRingHom ℝ).mapMatrix.toMonoidHom) γ

/-- Pullback of an SPD matrix along an invertible real matrix. -/
def SPD.pull {n : Type*} [Fintype n] [DecidableEq n] (p : SPD n) (g : GL n ℝ) : SPD n :=
  ⟨g.valᵀ * p.mat * g.val,
    Matrix.PosDef.conjTranspose_mul_mul_same p.posDef
      (Matrix.mulVec_injective_iff_isUnit.mpr g.isUnit)⟩

/-- Identity SPD matrix. -/
def SPD.id (n : Type*) [Fintype n] [DecidableEq n] : SPD n :=
  ⟨1, Matrix.PosDef.one⟩

/-- Gram SPD matrix of a frame g in GL(n, R). -/
def gram {n : Type*} [Fintype n] [DecidableEq n] (g : GL n ℝ) : SPD n :=
  (SPD.id n).pull g

/-- Coordinate ideal equals the unit ideal in Bezout form. -/
def Prim {n : Type*} [Fintype n] (x : n → ℤ) : Prop :=
  ∃ u : n → ℤ, x ⬝ᵥ u = 1

/-- Squared first minimum of an SPD form on nonzero integer vectors. -/
def minSq {n : Type*} [Fintype n] (p : SPD n) : ℝ :=
  ⨅ x : {x : n → ℤ // x ≠ 0}, p.eval (zv x.1)

/-- Dual frame g -> (g⁻¹)^T. -/
def dual {n : Type*} [Fintype n] [DecidableEq n] (g : GL n ℝ) : GL n ℝ :=
  star g⁻¹

/-- Frame thickness: squared first minimum of its Gram matrix. -/
def thick {n : Type*} [Fintype n] [DecidableEq n] (g : GL n ℝ) : ℝ :=
  minSq (gram g)

/-- Hermite-type basis constant matching Frames.basisFactor. -/
def basisFactor (d : ℕ) : ℝ :=
  (d : ℝ) ^ 2 * (4 : ℝ) ^ d

/-- Eligible frames with bounded dual-thick and primal-thick distortion. -/
def eligible {n : Type*} [Fintype n] [DecidableEq n] [Norm (Matrix n n ℝ)] :
    Set (GL n ℝ) :=
  {g | thick (dual g) * ‖g.val‖ ^ 2 ≤ basisFactor (Fintype.card n) ∧
       thick g * ‖g⁻¹.val‖ ^ 2 ≤ basisFactor (Fintype.card n)}

/-- Discrete separation under right multiplication by GL(n, Z). -/
def Separated {n : Type*} [Fintype n] [DecidableEq n] (s : Set (GL n ℝ)) : Prop :=
  ∀ g ∈ s, ∀ γ : GL n ℤ, g * zg γ ∈ s → γ = 1

/-- Measurable fundamental region inside eligible frames. -/
structure IsRegion {n : Type*} [Fintype n] [DecidableEq n] [Norm (Matrix n n ℝ)]
    [MeasurableSpace (GL n ℝ)] (s : Set (GL n ℝ)) : Prop where
  measurable : MeasurableSet s
  sub : s ⊆ eligible
  sep : Separated s
  cover : ∀ g : GL n ℝ, ∃ γ : GL n ℤ, g * zg γ ∈ s

/-- Axis-aligned half-open cube [a, b)^n. -/
def cube {n : Type*} (a b : ℝ) : Set (n → ℝ) :=
  Set.univ.pi fun _ => Set.Ico a b

/-- Preimage box of a frame g on [a, b)^n. -/
def box {n : Type*} [Fintype n] [DecidableEq n] (g : GL n ℝ) (a b : ℝ) : Set (n → ℝ) :=
  (g.val *ᵥ ·) ⁻¹' cube a b

/-- Absolute determinant |det g|. -/
def abdet {n : Type*} [Fintype n] [DecidableEq n] (g : GL n ℝ) : ℝ :=
  |g.val.det|

/-- Determinant band 1/2 <= |det g| <= 2. -/
def band {n : Type*} [Fintype n] [DecidableEq n] : Set (GL n ℝ) :=
  abdet ⁻¹' Set.Icc (1 / 2) 2

/-- Ambient matrix flattening map into R^(n x n). -/
def ambientVec {n : Type*} [Fintype n] [DecidableEq n] (g : GL n ℝ) : n × n → ℝ :=
  fun i => g.val i.2 i.1

/-- Pullback Lebesgue volume on GL(n, R) via ambientVec. -/
def vol {n : Type*} [Fintype n] [DecidableEq n] :
    @Measure (GL n ℝ) (borel (GL n ℝ)) :=
  letI : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
  Measure.comap ambientVec volume

/-- Sweet-spot target 1 (Frames): fundamental region existence, volume
invariance on SL-like determinant-1 two-sided multiplications, box volume
formula, and integer-packing volume bound (excluding Frames.Size already in
ClosureOaiPort01). -/
def FramesRegionAndPackingProp : Prop :=
  (∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
    ∃ s : Set (GL n ℝ),
      letI : MeasurableSpace (GL n ℝ) := borel _
      letI : Norm (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup.toNorm
      IsRegion s) ∧
  (∀ (n : Type) [Fintype n] [DecidableEq n] (S : Set (n → ℝ)),
    MeasurableSet S →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z : n → ℤ, x - y = zv z → z = 0) →
    volume S ≤ 1) ∧
  (∀ (n : Type) [Fintype n] [DecidableEq n] (g : GL n ℝ) (a b : ℝ),
    a ≤ b →
    volume (box g a b) = ENNReal.ofReal ((b - a) ^ Fintype.card n / |g.val.det|)) ∧
  (∀ (n : Type) [Fintype n] [DecidableEq n] (a b : GL n ℝ) (s : Set (GL n ℝ)),
    letI : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
    abdet a = 1 → abdet b = 1 → MeasurableSet s →
    vol ((fun x => a * x * b) ⁻¹' s) = vol s)

end Conjectures.Bsd.RcCoreP331V1.Frames

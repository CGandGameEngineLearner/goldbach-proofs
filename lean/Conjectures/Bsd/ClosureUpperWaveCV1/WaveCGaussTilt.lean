import Mathlib

/-!
Signature-only interface extracted mechanically from:
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
OAI/NumberTheory/HeckeWeil/M/Gauss/{Centered, Model, Tilt, Reader}.
Zero proof bodies, zero custom tactics, zero global instances.
Disjoint from ClosureHwGaussMillsExcess and ClosureExportHwCoreMega.M.
-/

noncomputable section

namespace Conjectures.Bsd.UpperWaveCV1.Gauss

open ProbabilityTheory MeasureTheory Real Set

/-- Sample space of real-valued observables indexed by `ι`. -/
abbrev Sample (ι : Type*) := ι → ℝ

/-- Span of coordinate projections on `Sample ι`. -/
def rvSpan (ι : Type*) : Submodule ℝ (Sample ι → ℝ) :=
  Submodule.span ℝ (range fun (i : ι) (ω : Sample ι) => ω i)

/-- Linear forms in model outcomes. -/
def RV (ι : Type*) := ↥(rvSpan ι)

/-- Evaluation of a linear form at an outcome. -/
def RV.eval {ι : Type*} (X : RV ι) (ω : Sample ι) : ℝ := X.val ω

/-- Negation of a linear form (zero global instance collision). -/
def RV.neg {ι : Type*} (X : RV ι) : RV ι := ⟨-X.val, (rvSpan ι).neg_mem X.property⟩

/-- Scalar multiple of a linear form (zero global instance collision). -/
def RV.smul {ι : Type*} (r : ℝ) (X : RV ι) : RV ι := ⟨r • X.val, (rvSpan ι).smul_mem r X.property⟩

/-- Coordinate projection as a linear form. -/
def coord {ι : Type*} (i : ι) : RV ι :=
  ⟨fun ω => ω i, Submodule.subset_span (mem_range_self i)⟩

/-- Centered Gaussian scalar variable. -/
structure Centered {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop where
  gaussian : HasGaussianLaw X P
  mean : ∫ ω, X ω ∂P = 0

/-- Joint centered Gaussian model specified via all finite linear combinations. -/
structure Model (ι : Type*) where
  P : Measure (Sample ι)
  prob : IsProbabilityMeasure P
  normal : ∀ X : RV ι, Centered P (RV.eval X)

/-- Covariance of two linear forms in the model. -/
def Model.c {ι : Type*} (S : Model ι) (X Y : RV ι) : ℝ :=
  covariance (RV.eval X) (RV.eval Y) S.P

/-- Translation of sample space by covariance with `X`. -/
def Model.shift {ι : Type*} (S : Model ι) (X : RV ι) (ω : Sample ι) (i : ι) : ℝ :=
  ω i + S.c (coord i) X

/-- Sub-sigma-algebra of events readable from a family of linear forms. -/
def sees {ι J : Type*} (X : J → RV ι) : MeasurableSpace (Sample ι) :=
  MeasurableSpace.comap (fun ω j => RV.eval (X j) ω) inferInstance

/-- Verbatim Gauss.Tilt and Gauss.Reader laws: shift-as-tilt, likelihood
upper/lower bounds, one- and two-sided Chernoff bounds, covariance agreement,
independence, and orthogonal shift invariance. -/
def WaveCGaussTiltChernoff : Prop :=
  ∀ (ι : Type) (S : Model ι),
    (∀ (X : RV ι),
      S.P.map (S.shift X) = S.P.tilted (fun ω => RV.eval X ω)) ∧
    (∀ (X : RV ι) (A : Set (Sample ι)), MeasurableSet A →
      S.P.real (S.shift X ⁻¹' A) =
        ∫ ω in A, exp (RV.eval X ω - S.c X X / 2) ∂S.P) ∧
    (∀ (X : RV ι) (A B : Set (Sample ι)) (u : ℝ), MeasurableSet A →
      (∀ ω ∈ A, S.c X X / 2 - RV.eval X ω ≤ u) →
      (∀ ω, S.shift X ω ∈ A → ω ∈ B) →
      S.P.real A ≤ exp u * S.P.real B) ∧
    (∀ (X : RV ι) (A B : Set (Sample ι)) (u : ℝ), MeasurableSet A →
      (∀ ω ∈ A, u ≤ -(S.c X X / 2) - RV.eval X ω) →
      (∀ ω ∈ A, S.shift X ω ∈ B) →
      exp u * S.P.real A ≤ S.P.real B) ∧
    (∀ (X : RV ι) (A : Set (Sample ι)) (a v : ℝ),
      0 ≤ a → 0 < v → S.c X X ≤ v →
      (∀ ω ∈ A, a ≤ |RV.eval X ω|) →
      S.P.real A ≤ 2 * exp (-a ^ 2 / (2 * v))) ∧
    (∀ (J : Type) (T : Model ι) (X : J → RV ι) (A : Set (Sample ι)),
      (∀ i j, S.c (X i) (X j) = T.c (X i) (X j)) →
      MeasurableSet[sees X] A →
      S.P.real A = T.P.real A) ∧
    (∀ (J K : Type) (X : J → RV ι) (Y : K → RV ι) (A B : Set (Sample ι)),
      (∀ i j, S.c (X i) (Y j) = 0) →
      MeasurableSet[sees X] A → MeasurableSet[sees Y] B →
      S.P.real (A ∩ B) = S.P.real A * S.P.real B) ∧
    (∀ (J : Type) (X : J → RV ι) (Y : RV ι) (A : Set (Sample ι)),
      (∀ i, S.c (X i) Y = 0) →
      MeasurableSet[sees X] A →
      ∀ ω, S.shift Y ω ∈ A ↔ ω ∈ A)

end Conjectures.Bsd.UpperWaveCV1.Gauss

import Conjectures.Bsd.ClosureUpperAirSubsV1.M03VeloLawDistance

/-!
Pure signature-only core for the Torque velocity marginal and projection layers
(OAI.NumberTheory.RankCircuits.Torque.Velocity.Marginal and .Projection), feeding
Por.Motion and Collision.Compass.

Covers: hinge tail tests for laws on the line, tail curves of kit points, charts
and twins of label maps, aims, and the sweet-spot propositions VeloMarginalProp
(tail-test uniqueness of probability laws and tail tests of pushed-forward plane
laws) and VeloProjectionProp (twin isometry and chart rigidity).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero placeholders, zero forbidden tokens.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirSubsV1.Velo

open OAI.NumberTheory.RankCircuits.Velo MeasureTheory

/-- A law on the line passes the hinge tail test with curve q. -/
def TailTest (μ : Measure ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, HasMean μ (fun x => hinge (x + c)) (q c)

/-- The tail curve of a kit point against a reference point. -/
def tailCurve {P : Type*} [Lattice P] [Zero P] [Kit P] (x y : P) (c : ℝ) : ℝ :=
  D (shift x c ⊔ y) y

/-- A chart: a label map fixing zero, commuting with shifts, max, and min. -/
structure Chart {P : Type*} [Lattice P] [Zero P] [Kit P] (R : Label → P) : Prop where
  zero : R (fun _ => 0) = 0
  shifted {f : Label} : PL f → ∀ c : ℝ, R (fun z => f z + c) = shift (R f) c
  sup {f g : Label} : PL f → PL g → R (fun z => max (f z) (g z)) = R f ⊔ R g
  inf {f g : Label} : PL f → PL g → R (fun z => min (f z) (g z)) = R f ⊓ R g

/-- Twin charts in two kits with equal traces on PL labels. -/
structure Twin {P : Type*} [Lattice P] [Zero P] [Kit P]
    {Q : Type*} [Lattice Q] [Zero Q] [Kit Q] (R : Label → P) (S : Label → Q) : Prop where
  left : Chart R
  right : Chart S
  mass {f : Label} : PL f → tr (R f) = tr (S f)

/-- The aim of a label map: its values on linear labels. -/
def aim {P : Type*} [Lattice P] [Zero P] [Kit P] (R : Label → P) (v : Phase) : P :=
  R (fun z => v.1 * z.1 + v.2 * z.2)

/-- Sweet-spot target (Velocity Marginal on top of the law layer, about 800 to 1,300
lines): (1) probability laws on the line with the same hinge tail curve coincide;
(2) every plane carries a probability law representing traces whose push-forwards
under PL labels and under differences of PL labels pass the tail tests of the
rendered points. Together these identify every one-dimensional marginal of the
plane law. -/
def VeloMarginalProp : Prop :=
  (∀ (μ ν : Measure ℝ) (q : ℝ → ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      TailTest μ q → TailTest ν q → μ = ν) ∧
  (∀ (P : Type) [Lattice P] [Zero P] [Kit P] (A : Plane P),
    ∃ μ : Measure Phase, IsProbabilityMeasure μ ∧
      (∀ f : Label, PL f → HasMean μ f (tr (A.render f))) ∧
      (∀ f : Label, PL f → TailTest (μ.map f) (tailCurve (A.render f) 0)) ∧
      (∀ f g : Label, PL f → PL g →
        TailTest (μ.map (fun z => f z - g z)) (tailCurve (A.render f) (A.render g))))

/-- Sweet-spot target (Velocity Projection on top of the label, tilt, and distance
layers, about 700 to 1,200 lines): (1) twin charts in two kits are isometric on PL
labels; (2) a chart whose aim matches a plane base agrees with the render map on PL
labels; (3) a monotone label map with the render traces that agrees with a chart on
affine labels agrees with it on all PL labels. -/
def VeloProjectionProp : Prop :=
  (∀ (P Q : Type) [Lattice P] [Zero P] [Kit P] [Lattice Q] [Zero Q] [Kit Q]
      (R : Label → P) (S : Label → Q), Twin R S →
      ∀ f g : Label, PL f → PL g → D (R f) (R g) = D (S f) (S g)) ∧
  (∀ (P : Type) [Lattice P] [Zero P] [Kit P] (A : Plane P) (R : Label → P), Chart R →
      (∀ v : Phase, aim R v = A.base v) → ∀ f : Label, PL f → R f = A.render f) ∧
  (∀ (P : Type) [Lattice P] [Zero P] [Kit P] (R S : Label → P), Chart R →
      (∀ f g : Label, PL f → PL g → f ≤ g → S f ≤ S g) →
      (∀ f : Label, PL f → tr (S f) = tr (R f)) →
      (∀ a b c : ℝ, S (fun z => a * z.1 + b * z.2 + c) = R (fun z => a * z.1 + b * z.2 + c)) →
      ∀ f : Label, PL f → S f = R f)

end Conjectures.Bsd.UpperAirSubsV1.Velo

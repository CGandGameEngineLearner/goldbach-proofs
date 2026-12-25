import Conjectures.Bsd.ClosureUpperAirSubsV1.M02VeloTiltPush

/-!
Pure signature-only core for the Torque velocity law and distance layers
(OAI.NumberTheory.RankCircuits.Torque.Velocity.Law and .Distance). The plane law
is the measure that Por.Body integrates against, so this is the measure-theoretic
heart of Por.Motion and Collision.Compass.

Covers: integrable means HasMean, the hinge function, and the sweet-spot
proposition VeloLawDistanceProp (existence of a representing probability law via
Riesz-Markov-Kakutani, hinge formula, distance formula, and pairing formula).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero placeholders, zero forbidden tokens.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirSubsV1.Velo

open OAI.NumberTheory.RankCircuits.Velo MeasureTheory

/-- A function is integrable with the given mean. -/
structure HasMean {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (a : ℝ) :
    Prop where
  integrable : Integrable f μ
  val : ∫ x, f x ∂μ = a

/-- The squared positive part. -/
def hinge (x : ℝ) : ℝ := (max x 0) ^ 2

/-- Sweet-spot target (Velocity Law plus Distance, about 800 to 1,300 lines):
for every plane there is a probability law on the phase plane whose mean of every
PL label is the trace of its render, and under the same law the hinge of a
difference, the squared difference, and the product of two PL labels have means
given by the kit distance and kit pairing of the rendered points. -/
def VeloLawDistanceProp : Prop :=
  ∀ (P : Type) [Lattice P] [Zero P] [Kit P] (A : Plane P),
    ∃ μ : Measure Phase, IsProbabilityMeasure μ ∧
      (∀ f : Label, PL f → HasMean μ f (tr (A.render f))) ∧
      (∀ f g : Label, PL f → PL g →
        HasMean μ (fun z => hinge (f z - g z))
          (D (A.render f ⊔ A.render g) (A.render g))) ∧
      (∀ f g : Label, PL f → PL g →
        HasMean μ (fun z => (f z - g z) ^ 2) (D (A.render f) (A.render g))) ∧
      (∀ f g : Label, PL f → PL g →
        HasMean μ (fun z => f z * g z) (pair (A.render f) (A.render g)))

end Conjectures.Bsd.UpperAirSubsV1.Velo

import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Schedule

/-!
# Peres's common continuum question

The exact positive-probability proposition is defined in Peres.Model.
The theorems in this file are conditional. To use them unconditionally,
one must supply the field and local-set laws, the Brownian comparisons,
and the history and energy data.
-/

open MeasureTheory
noncomputable section
namespace Peres

/-- For every fixed, admissible deformation and long rectangle, supply
the five comparison schemes with the probability of that exact event.
Their lower bounds are meaningful even when this probability is zero. -/
def BrownianTransfer (A : FieldModel) : Prop :=
  ∀ (P : Measure PathR), BrownianLaw P → ∀ d : LongCrossingData, d.Valid →
    Nonempty (A.PatternInput (crossingProbability P d))

theorem zero_of_inputs (A : FieldModel) (transfer : BrownianTransfer A)
    (resolution : A.ResolutionInput) : ZeroProbability := by
  intro P hp
  apply (zero_iff_long hp).mpr
  intro d hd
  obtain ⟨B⟩ := transfer P hp d hd
  exact FieldModel.not_positive B resolution

theorem singleton_components_of_inputs (A : FieldModel) (transfer : BrownianTransfer A)
    (resolution : A.ResolutionInput) (P : Measure PathR) (hp : BrownianLaw P) :
    ∀ᵐ z ∂pairLaw P, ∀ x ∈ trace z.1 ∩ trace z.2,
      connectedComponentIn (trace z.1 ∩ trace z.2) x = {x} :=
  (zero_iff_components P).mp (zero_of_inputs A transfer resolution P hp)

/-- Conditional negation of the unmodified problem statement. -/
theorem refutation_of_inputs (A : FieldModel) (transfer : BrownianTransfer A)
    (resolution : A.ResolutionInput) :
    ¬ Peres.Problem :=
  target_false_iff_zero.mpr (zero_of_inputs A transfer resolution)

theorem transfer_of_schedules (A : FieldModel) (B : A.LocalSets) (T : B.Transport) :
    BrownianTransfer A := fun _ hp _ hd => B.inputs T hp hd

/-- A more explicit sufficient condition, using equality in law of the
closed sets, a finite schedule of confined path pieces, and rotations
on the actual selected graph measures. -/
theorem refutation_of_schedules (A : FieldModel) (B : A.LocalSets)
    (T : B.Transport) (H : A.HistoryInput) :
    ¬ Peres.Problem :=
  refutation_of_inputs A (transfer_of_schedules A B T) (A.resolution_of_history H)

theorem zero_of_schedules (A : FieldModel) (B : A.LocalSets)
    (T : B.Transport) (H : A.HistoryInput) : ZeroProbability :=
  zero_of_inputs A (transfer_of_schedules A B T) (A.resolution_of_history H)

end Peres
end

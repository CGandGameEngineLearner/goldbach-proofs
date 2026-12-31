-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Motives.Assembly.NumberFieldCurve
import GaussianModel.Foundations.Motives.GaloisCurves.ExtensionCurves
import GaussianModel.Foundations.Motives.Crossings.Main
import GaussianModel.Foundations.Motives.NumberFields.Main
import GaussianModel.Foundations.Motives.Readings.Main
import GaussianModel.Foundations.Motives.Recurrence.Main

namespace GaussianFoundations.Motives
open Integers

instance : GaloisCurveConstruction.AllCrossings := ⟨fun h => ⟨inferInstance, h.primeCrossings⟩⟩

section
variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {F : Frobenii Θ.primes} (s : Supplies Θ F)
include s

theorem Supplies.recurrence {A} (r : Recurrent Θ.primes A) : ∃ (Z : Flow) (M : Cover Θ Z), HasTower F M ∧ LiesAlong M.act A := by
  obtain ⟨Ω, cl⟩ := (fieldOfIntegers.2 L Θ).1.embeds
  obtain ⟨u, dense⟩ := TopologicalSpace.exists_dense_seq ℝ
  obtain ⟨Z, N, T, m⟩ := s.countable cl fun n => r.mem_closure cl (u n)
  exact ⟨Z, N, T, r.liesAlong N fun ξ => dense.induction_on ξ ((N.field.closed _).preimage r.uniformContinuous.continuous) m⟩

theorem Supplies.appendix : Appendix Θ F where
  curves := s.curves
  lFunctions lie b := b.hasLFunctions lie
  numberFields := let ⟨_, _, h, _⟩ := s.composita _ fun _ => Θ.cover; h.numberFields
  composita := s.composita
  recurrence := s.recurrence
  allCurves := s.energies.elim fun _ h => h.allCurves s.recurrence

end

end GaussianFoundations.Motives

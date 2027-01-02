-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.Adeles.UnitaryGroups.UnimodularityFromLattice
import Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
import Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
open MeasureTheory
namespace UnitaryWhittaker
open UnitaryLift
theorem tMeasU : TMeasU := fun E _ _ _ n _ => by
  have := LatticeUnimodularity.discΓ (S := OddFormMatrix n (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))
  obtain ⟨D, -, hD⟩ := LocalHarmonicAnalysis.exists_fd (ΓU (OddFormMatrix n (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)))
  obtain ⟨ν, F, hq⟩ := LatticeUnimodularity.exists_isQ_radU (unitaryDatumG E n) (unitaryDatumG E n).neg
  refine ⟨{ μ := Measure.haar, haar := inferInstance, D := D, fd := ?_, ν := ν, F := F, q := ?_ }⟩
  · rw [Pl.ΓG_eq]; exact hD _
  · rw [Pl.ΓG_eq]; exact hq
end UnitaryWhittaker

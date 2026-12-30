-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodFibres
import Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ContinuousFamiliesWeilPairing
import Functoriality.SmallRank.ModuliSpaces.PeriodMap.ProjectiveModules
import Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodDiscreteness
import Functoriality.SmallRank.ModuliSpaces.PeriodMap.Normalisation
import Functoriality.SmallRank.ModuliSpaces.PeriodMap.ExponentialMap
import Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ExponentialNaturality
namespace UnitaryShimuraModels
open PeriodMap₃ in
theorem periodExists_of_hypotheses (per : UniformisationInFamilies) (uniformisationExists₄ : UniformisationExists₂) (unsurj : UniformisationSurjective₃) (uniff : UnIff) (ent : Entry) (lv : LevelStructureCalculus)
    (rc : RelCalc) (ob : ModuliObjectBaseChange) : PerEx :=
  perEx ⟨exponentialCalculus_holds, presentationIsomorphism_holds₂, presentationOfUniformisation_holds, comparison_holds₂, auxiliary_statement_holds₃, one_holds₂, periodDiscreteness_holds, spanPsi_holds, presentationTransport_holds₂, continuousFamilyCalculus_holds, torsion_continuity,
    weilPairing_continuity, chart_localisation_holds, shrink_holds, vector_normalisation, matrix_det_normalisation, projective_free_after_localisation, per, uniformisationExists₄, unsurj, uniff, ent, lv, rc, ob⟩
end UnitaryShimuraModels

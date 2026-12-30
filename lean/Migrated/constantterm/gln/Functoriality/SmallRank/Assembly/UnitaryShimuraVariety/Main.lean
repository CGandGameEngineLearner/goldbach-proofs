-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.CanonicalLifts
import Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodExistence
import Functoriality.SmallRank.ModuliSpaces.PELDatum.Existence
import Functoriality.SmallRank.ModuliSpaces.PELDatum.GoodPlaces
namespace UnitaryShimuraModels
theorem Done.perEx : PerEx :=
  periodExists_of_hypotheses Done.per Done.uniformisationExists_holds₂ Done.unSurj Done.unIff Done.entry Done.levelStructureCalculus_holds₂ Done.relCalc Done.moduliObjectBaseChange_holds
theorem shVar : UnitarySimilitudeShimura.ShVar := Done.shVar_of'' divisionAlgebraDatumExists_holds pelDatumDictionary_holds₂ Done.perEx
end UnitaryShimuraModels

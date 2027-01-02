-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LevelChoice
import Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.WhittakerGrowthRationality
import Functoriality.SmallRank.LFunctions.UnitarySections.Main
import Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.WeakIntegrals
namespace UnitaryLift
theorem rat : IntertwiningRationalityAll := tRat iwasawaPropertiesAll_holds
theorem local_zeta_integral_nonvanishing : LocalZetaConstantNonzeroAll := T22b_of_TIwa iwasawaPropertiesAll_holds
theorem s0 : AuxiliaryPlaceVariantAll := auxiliaryPlaceVariantAll_of_iwasawa tQ iwasawaPropertiesAll_holds
theorem line : LineRestrictionAll := tLine iwasawaPropertiesAll_holds tFlat sec rat local_zeta_integral_rational local_zeta_integral_nonvanishing
theorem unr' : UnramifiedFamilyComputation := tUnr' iwasawaPropertiesAll_holds tFlat sec rat local_zeta_integral_rational unramified_zeta_integral_formula casselmanShalikaFamiliesAll_holds
theorem tw : TTw := tTw iwasawaPropertiesAll_holds tFlat sec rat local_zeta_integral_rational local_zeta_integral_nonvanishing
end UnitaryLift

-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LocalTheorems
import Functoriality.SmallRank.PadicGroups.CasselmanShalika.Main02
import Functoriality.SmallRank.PadicGroups.GindikinKarpelevich.SplitCase
namespace UnitaryLift
theorem cs : UnitaryCasselmanShalikaAll := tCS iwasawaPropertiesAll_holds sphOne
theorem spherical_intertwining_factor : SphericalIntertwiningFactorAll := tMsph tFlat casselmanShalikaFamiliesAll_holds sec rat
theorem unr : UnramifiedComputationAll := tUnr unr' spherical_intertwining_factor casselmanShalikaFamiliesAll_holds
theorem lift (hS : RankinSelbergTheory.Sha) (hF : RankinSelbergTheory.GlobalFunctionalEquation₂) (h2 : RankinSelbergTheory.H2) : LocalFactorsLiftProperties := tLift cs hS hF h2
end UnitaryLift

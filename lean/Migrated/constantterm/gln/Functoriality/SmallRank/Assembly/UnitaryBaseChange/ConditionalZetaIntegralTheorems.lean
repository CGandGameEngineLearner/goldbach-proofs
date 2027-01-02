-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.Main
import Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements
import Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Main
import Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.SeparationOfConstants
import Functoriality.SmallRank.Adeles.UnitaryGroups.FundamentalDomain
import Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.SmoothVectors
import Functoriality.SmallRank.AutomorphicForms.UnitaryWhittakerModels.ArchimedeanWhittakerComponent
import Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.DualWhittakerFunction
import Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.EulerProduct
import Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.SemilocalHolomorphy
import Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ArchimedeanNonvanishing
import Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FourierExpansion
import Functoriality.SmallRank.Adeles.UnitaryGroups.UnipotentLayers
import Functoriality.SmallRank.Adeles.UnitaryGroups.IntegrationFormulas
import Functoriality.SmallRank.LFunctions.UnitaryUnfolding.Main
import Functoriality.SmallRank.LFunctions.UnitaryUnfolding.PartialNonvanishing
import Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.FunctionalEquation
import Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Main
import Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.SphericalWhittakerNonvanishing
import Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ExtensionByZero
import Functoriality.SmallRank.LFunctions.UnitaryConverse.Hypotheses
open Filter
namespace UnitaryWhittaker
open UnitaryLift
variable (U : AllEntireAndUnfolding)
include U
theorem allEntireAndUnfolding_conditional : AllEntireAndUnfolding := U
theorem tConvR : TConvR := fun B E _ _ _ n ψ m hu hn pl sm h ex =>
  have lw : LocalWhittakerUniqueness₂ ψ n := ⟨fun v => tWh E n v _ hn (pl.2.2.2.2.2.2.1 v),
    pl.2.2.2.2.2.2.2.1.mono fun v h => (tSphOne UnitaryLift.iwasawaPropertiesAll_holds E n v _ hn (pl.2.2.2.2.2.2.1 v) h).1⟩
  tConvR' B E n ψ m hu hn pl sm h (tFlath B E n ψ m hu hn pl sm lw) (globalSection_holds B E n ψ m hu hn pl h)
    (tEuler B E n ψ m hu hn pl).2.1 ex (allEntireAndUnfolding_conditional U B E n ψ m hu hn pl sm h).2
theorem gt : GlobalIngredients := ⟨base, tH, tAdmL, tBasic, tHecke, tBruhat, tLevi', tEis, tPl, allSmoothedVectorProperties_holds, tFlath, whittakerComponent_holds, globalSection_holds, tEuler,
  tConvR U, tNonvan, allEntireAndUnfolding_conditional U⟩
theorem endGlob : EndGlob := endGlob_of (gt U) tWh (tSphOne UnitaryLift.iwasawaPropertiesAll_holds)
theorem endEq (l : Loc) (js : RankinSelbergTheory.JacquetShalikaBound₂) : EndEq := endEq_of base (endGlob U) l js tII (t32 partialLFunctionNonvanishing_holds) tEq cuspidalDensityOnTori
theorem unitaryZetaEquation_conditional (l : Loc) (js : RankinSelbergTheory.JacquetShalikaBound₂) : UnitaryConverseTheorem.UnitaryZetaEquation := fun n _ _ hn =>
  ⟨0, fun κ _ E _ _ _ hE _ ψ m σ0 ℒ _ hL => endEq U l js E n κ ψ m σ0 ℒ hE hn hL⟩
theorem tNV (l : Loc) (js : RankinSelbergTheory.JacquetShalikaBound₂) : NonvanishingStatement := nonvanishing_of_gammaRatioProductOneAll base (endGlob U) l js tII (t32 partialLFunctionNonvanishing_holds) cuspidalDensityOnTori
omit U in
theorem existsRealPlaceGenericComponent_holds : ExistsRealPlaceGenericComponent := real_place_generic_component_of_hypotheses existsGenericUnitaryRepLargeStep' fun _ _ _ _ _ ψ w => Pl.re_form ψ w
end UnitaryWhittaker
